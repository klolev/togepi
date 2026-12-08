module

public import Togepi.Core.Bundle

@[expose] public section

open Lean (Json toJson)

namespace Togepi

def fieldManager : String := "togepi"
def ownerLabel : String := "togepi.dev/manifest"
def managedByLabel : String := "app.kubernetes.io/managed-by"

def validLabelValue (value : String) : Bool :=
  let chars := value.toList
  value.length ≤ 63 && (chars.isEmpty ||
    ((chars.headD ' ').isAlphanum && (chars.getLast?.getD ' ').isAlphanum
      && chars.all fun c => c.isAlphanum || "-_.".contains c))

def stamp (owner : String) (object : Json) : Json :=
  let metadata := object.getObjValD "metadata"
  let labels := (metadata.getObjValD "labels").mergeObj <| Json.mkObj
    [(managedByLabel, toJson fieldManager), (ownerLabel, toJson owner)]
  object.setObjVal! "metadata" (metadata.setObjVal! "labels" labels)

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

def ownerOf? (object : Json) : Option String :=
  (((object.getObjValD "metadata").getObjValD "labels").getObjValAs? String ownerLabel).toOption

structure Plan where
  prune : List ObjectId
  conflicts : List (ObjectId × String)

def plan (owner : String) (desired : List ObjectId) (live : List Json) : Plan where
  prune := List.mergeSort (le := fun a b => a.applyPhase ≥ b.applyPhase) <| live.filterMap fun object => do
    guard (ownerOf? object == some owner && appliedByTogepi object)
    let id ← ObjectId.ofJson? object
    guard !(desired.any (·.sameObject id))
    return id
  conflicts := live.filterMap fun object => do
    let other ← ownerOf? object
    guard (other != owner)
    let id ← ObjectId.ofJson? object
    guard (desired.any (·.sameObject id))
    return (id, other)

structure Cluster where
  context : Option String := none

structure Output where
  exitCode : UInt32
  stdout : String
  stderr : String

def Cluster.kubectl (cluster : Cluster) (args : Array String) (input : String := "") : IO Output := do
  let contextArgs := cluster.context.map (#["--context", ·]) |>.getD #[]
  let child ← IO.Process.spawn
    { cmd := "kubectl", args := contextArgs ++ args, stdin := .piped, stdout := .piped, stderr := .piped }
  let stdout ← IO.asTask child.stdout.readToEnd
  let stderr ← IO.asTask child.stderr.readToEnd
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let exitCode ← child.wait
  return ⟨exitCode, ← IO.ofExcept stdout.get, ← IO.ofExcept stderr.get⟩

def Cluster.run (cluster : Cluster) (args : Array String) (input : String := "") : IO String := do
  let output ← cluster.kubectl args input
  unless output.exitCode == 0 do
    throw <| .userError s!"kubectl {" ".intercalate args.toList} failed: {output.stderr.trimAsciiEnd}"
  return output.stdout

def Cluster.bestEffort (cluster : Cluster) (args : Array String) : IO String := do
  let output ← cluster.kubectl args
  unless output.exitCode == 0 do
    if output.stdout.trimAscii.isEmpty then
      throw <| .userError s!"kubectl {" ".intercalate args.toList} failed: {output.stderr.trimAsciiEnd}"
    IO.eprintln s!"togepi: warning: {output.stderr.trimAsciiEnd}"
  return output.stdout

def Cluster.managed (cluster : Cluster) : IO (List Json) := do
  let resources := (← cluster.bestEffort #["api-resources", "--verbs=list,delete", "-o", "name"]).splitOn "\n"
    |>.filter (!·.isEmpty)
  let listed ← cluster.bestEffort #["get", ",".intercalate resources, "--all-namespaces",
    "--selector", ownerLabel, "--show-managed-fields", "--output", "json"]
  match Json.parse listed >>= (·.getObjValAs? (Array Json) "items") with
  | .ok items => return items.toList
  | .error e => throw <| .userError s!"can't read the cluster's objects: {e}"

def Manifest.stamped (manifest : Manifest) (owner : String) : String :=
  Json.toYamlDocuments (manifest.ordered.map (stamp owner ·.json))

def Manifest.plan (manifest : Manifest) (cluster : Cluster) (owner : String) : IO Plan := do
  unless validLabelValue owner do
    throw <| .userError s!"{owner} can't be a label value: use at most 63 letters, digits, '-', '_' or '.'"
  let plan := Togepi.plan owner (manifest.bundle.objects.map (·.id)) (← cluster.managed)
  unless plan.conflicts.isEmpty do
    throw <| .userError <| "objects managed by another manifest:\n" ++ "\n".intercalate
      (plan.conflicts.map fun (id, other) => s!"  {id} ({other})")
  return plan

def serverSideArgs : List String := ["--server-side", s!"--field-manager={fieldManager}", "-f", "-"]

def Manifest.diff (manifest : Manifest) (cluster : Cluster) (owner : String) : IO String := do
  let plan ← manifest.plan cluster owner
  let output ← cluster.kubectl ("diff" :: serverSideArgs).toArray (manifest.stamped owner)
  unless output.exitCode ≤ 1 do
    throw <| .userError s!"kubectl diff failed: {output.stderr.trimAsciiEnd}"
  return output.stdout ++ String.join (plan.prune.map (s!"prune {·}\n"))

def Manifest.apply (manifest : Manifest) (cluster : Cluster) (owner : String) : IO String := do
  let plan ← manifest.plan cluster owner
  let applied ← if manifest.bundle.objects.isEmpty then pure "" else
    cluster.run ("apply" :: serverSideArgs).toArray (manifest.stamped owner)
  if plan.prune.isEmpty then return applied
  let pruned ← cluster.run #["delete", "--ignore-not-found", "-f", "-"] (Json.toYamlDocuments (plan.prune.map (·.stub)))
  return applied ++ pruned

end Togepi
