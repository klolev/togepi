module

public import Togepi.Core.Bundle

@[expose] public section

open Lean (Json toJson)

namespace Togepi

def fieldManager : String := "togepi"
def ownerLabel : String := "togepi.dev/manifest"
def managedByLabel : String := "app.kubernetes.io/managed-by"
def hashAnnotation : String := "togepi.dev/hash"

def validLabelValue (value : String) : Bool :=
  let chars := value.toList
  value.length ≤ 63 && (chars.isEmpty ||
    ((chars.headD ' ').isAlphanum && (chars.getLast?.getD ' ').isAlphanum
      && chars.all fun c => c.isAlphanum || "-_.".contains c))

def addMetadata (field : String) (entries : List (String × Json)) (object : Json) : Json :=
  let metadata := object.getObjValD "metadata"
  object.setObjVal! "metadata" (metadata.setObjVal! field ((metadata.getObjValD field).mergeObj (Json.mkObj entries)))

def stamp (owner : String) (object : Json) : Json :=
  addMetadata "labels" [(managedByLabel, toJson fieldManager), (ownerLabel, toJson owner)] object

def AnyObject.hash (o : AnyObject) : String := toString (Hashable.hash o.json.compress)

def AnyObject.stamped (owner : String) (o : AnyObject) : Json :=
  let json := stamp owner o.json
  if o.recreateOnChange then addMetadata "annotations" [(hashAnnotation, toJson o.hash)] json else json

def ObjectId.sameObject (a b : ObjectId) : Bool :=
  a.gvk.group == b.gvk.group && a.gvk.kind == b.gvk.kind && a.name == b.name && a.ns == b.ns

def ObjectId.ofJson? (object : Json) : Option ObjectId := do
  let apiVersion ← (object.getObjValAs? String "apiVersion").toOption
  let kind ← (object.getObjValAs? String "kind").toOption
  let metadata := object.getObjValD "metadata"
  let name ← (metadata.getObjValAs? String "name").toOption
  let (group, version) := match apiVersion.splitOn "/" with
    | [group, version] => (group, version)
    | _ => ("", apiVersion)
  return ⟨⟨group, version, kind⟩, name, (metadata.getObjValAs? String "namespace").toOption⟩

def ObjectId.stub (id : ObjectId) : Json :=
  Json.mkObj
    [ ("apiVersion", toJson id.gvk.apiVersion), ("kind", toJson id.gvk.kind)
    , ("metadata", compactObject [("name", toJson id.name), ("namespace", toJson id.ns)]) ]

def appliedByTogepi (object : Json) : Bool :=
  match (object.getObjValD "metadata").getObjValD "managedFields" with
  | .arr entries => entries.any fun entry =>
      entry.getObjValD "manager" == toJson fieldManager && entry.getObjValD "operation" == toJson "Apply"
  | _ => false

def metadataValue? (field key : String) (object : Json) : Option String :=
  (((object.getObjValD "metadata").getObjValD field).getObjValAs? String key).toOption

def ownerOf? (object : Json) : Option String := metadataValue? "labels" ownerLabel object

structure Plan where
  prune : List ObjectId
  conflicts : List (ObjectId × String)
  recreate : List ObjectId
  unhashed : List AnyObject

def plan (owner : String) (objects : List AnyObject) (live : List Json) : Plan :=
  let desired := objects.map (·.id)
  let owned := live.filter (ownerOf? · == some owner)
  let liveHash (o : AnyObject) : Option (Option String) := do
    guard o.recreateOnChange
    let object ← owned.find? fun object => (ObjectId.ofJson? object).any (·.sameObject o.id)
    return metadataValue? "annotations" hashAnnotation object
  { prune := List.mergeSort (le := fun a b => a.applyPhase ≥ b.applyPhase) <| owned.filterMap fun object => do
      guard (appliedByTogepi object)
      let id ← ObjectId.ofJson? object
      guard !(desired.any (·.sameObject id))
      return id
    conflicts := live.filterMap fun object => do
      let other ← ownerOf? object
      guard (other != owner)
      let id ← ObjectId.ofJson? object
      guard (desired.any (·.sameObject id))
      return (id, other)
    recreate := objects.filterMap fun o => do
      let applied ← (← liveHash o)
      guard (applied != o.hash)
      return o.id
    unhashed := objects.filter fun o => liveHash o == some none }

structure Output where
  exitCode : UInt32
  stdout : String
  stderr : String

def Kubeconfig.args (cluster : Kubeconfig) : Array String :=
  (cluster.path.map (#["--kubeconfig", ·])).getD #[] ++ (cluster.context.map (#["--context", ·])).getD #[]

def Kubeconfig.kubectl (cluster : Kubeconfig) (args : Array String) (input : String := "") : IO Output := do
  let child ← IO.Process.spawn
    { cmd := "kubectl", args := cluster.args ++ args, stdin := .piped, stdout := .piped, stderr := .piped }
  let stdout ← IO.asTask child.stdout.readToEnd
  let stderr ← IO.asTask child.stderr.readToEnd
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let exitCode ← child.wait
  return ⟨exitCode, ← IO.ofExcept stdout.get, ← IO.ofExcept stderr.get⟩

def Kubeconfig.run (cluster : Kubeconfig) (args : Array String) (input : String := "") : IO String := do
  let output ← cluster.kubectl args input
  unless output.exitCode == 0 do
    throw <| .userError s!"kubectl {" ".intercalate args.toList} failed: {output.stderr.trimAsciiEnd}"
  return output.stdout

def Kubeconfig.bestEffort (cluster : Kubeconfig) (args : Array String) : IO String := do
  let output ← cluster.kubectl args
  unless output.exitCode == 0 do
    if output.stdout.trimAscii.isEmpty then
      throw <| .userError s!"kubectl {" ".intercalate args.toList} failed: {output.stderr.trimAsciiEnd}"
    IO.eprintln s!"togepi: warning: {output.stderr.trimAsciiEnd}"
  return output.stdout

def Kubeconfig.managed (cluster : Kubeconfig) : IO (List Json) := do
  let resources := (← cluster.bestEffort #["api-resources", "--verbs=list,delete", "-o", "name"]).splitOn "\n"
    |>.filter (!·.isEmpty)
  let listed ← cluster.bestEffort #["get", ",".intercalate resources, "--all-namespaces",
    "--selector", ownerLabel, "--show-managed-fields", "--output", "json"]
  match Json.parse listed >>= (·.getObjValAs? (Array Json) "items") with
  | .ok items => return items.toList
  | .error e => throw <| .userError s!"can't read the objects of {cluster}: {e}"

def stampedYaml (owner : String) (objects : List AnyObject) (skip : List ObjectId := []) : String :=
  Json.toYamlDocuments <| (objects.filter fun o => !skip.any (·.sameObject o.id)).map (·.stamped owner)

def serverSideArgs : List String := ["--server-side", s!"--field-manager={fieldManager}", "-f", "-"]

def Kubeconfig.plan (cluster : Kubeconfig) (owner : String) (objects : List AnyObject) : IO Plan := do
  let plan := Togepi.plan owner objects (← cluster.managed)
  unless plan.conflicts.isEmpty do
    throw <| .userError <| s!"objects in {cluster} managed by another manifest:\n" ++ "\n".intercalate
      (plan.conflicts.map fun (id, other) => s!"  {id} ({other})")
  let changed ← plan.unhashed.filterM fun o => do
    return (← cluster.kubectl ("diff" :: serverSideArgs).toArray (stampedYaml owner [{ o with recreateOnChange := false }])).exitCode != 0
  return { plan with recreate := plan.recreate ++ changed.map (·.id) }

def Kubeconfig.delete (cluster : Kubeconfig) (objects : List ObjectId) : IO String :=
  if objects.isEmpty then pure "" else
    cluster.run #["delete", "--ignore-not-found", "-f", "-"] (Json.toYamlDocuments (objects.map (·.stub)))

structure Target where
  cluster : Kubeconfig
  objects : List AnyObject
  plan : Plan

def Manifest.targets (manifest : Manifest) (owner : String) (context : Option String) : IO (List Target) := do
  unless validLabelValue owner do
    throw <| .userError s!"{owner} can't be a label value: use at most 63 letters, digits, '-', '_' or '.'"
  let objects := manifest.ordered
  let clusters := Bundle.clusters objects
  if context.isSome && clusters.any (·.isSome) then
    throw <| .userError "--context only applies to manifests without kubeconfig blocks"
  let fallback : Kubeconfig := { context }
  (if clusters.isEmpty then [none] else clusters).mapM fun cluster => do
    let members := objects.filter (·.cluster == cluster)
    let cluster := cluster.getD fallback
    return { cluster, objects := members, plan := ← cluster.plan owner members }

def Manifest.reconcile (manifest : Manifest) (owner : String) (context : Option String)
    (action : Target → IO String) : IO String := do
  let targets ← manifest.targets owner context
  let named := manifest.bundle.objects.any (·.cluster.isSome)
  return String.join (← targets.mapM fun target => do
    let output ← action target
    return if named && !output.isEmpty then s!"# {target.cluster}\n{output}" else output)

def Target.diff (target : Target) (owner : String) : IO String := do
  let output ← target.cluster.kubectl ("diff" :: serverSideArgs).toArray
    (stampedYaml owner target.objects target.plan.recreate)
  unless output.exitCode ≤ 1 do
    throw <| .userError s!"kubectl diff failed on {target.cluster}: {output.stderr.trimAsciiEnd}"
  return output.stdout ++ String.join (target.plan.recreate.map (s!"recreate {·}\n") ++ target.plan.prune.map (s!"prune {·}\n"))

def Target.apply (target : Target) (owner : String) : IO String := do
  let deleted ← target.cluster.delete target.plan.recreate
  let applied ← if target.objects.isEmpty then pure "" else
    target.cluster.run ("apply" :: serverSideArgs).toArray (stampedYaml owner target.objects)
  return deleted ++ applied ++ (← target.cluster.delete target.plan.prune)

def Manifest.diff (manifest : Manifest) (owner : String) (context : Option String) : IO String :=
  manifest.reconcile owner context (·.diff owner)

def Manifest.apply (manifest : Manifest) (owner : String) (context : Option String) : IO String :=
  manifest.reconcile owner context (·.apply owner)

end Togepi
