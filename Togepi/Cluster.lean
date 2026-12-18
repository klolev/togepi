module

public import Togepi.Expected
public import Togepi.Admission
public import Togepi.Core.YamlParse
public import Togepi.Core.Base64
public import Togepi.Certificate
public import Std.Time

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

def AnyObject.stamped (owner : String) (o : AnyObject) (hashed : Bool := true) : Json :=
  if o.external.isSome then o.json else
  let json := stamp owner o.json
  if hashed && o.recreates then addMetadata "annotations" [(hashAnnotation, toJson o.hash)] json else json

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
  taken : List ObjectId := []

def condition? (object : Json) (type : String) : Option Json :=
  match (object.getObjValD "status").getObjValD "conditions" with
  | .arr conditions => conditions.find? fun c => c.getObjValD "type" == Json.str type && c.getObjValD "status" == Json.str "True"
  | _ => none

def plan (owner : String) (objects : List AnyObject) (live : List Json) : Plan :=
  let desired := objects.map (·.id)
  let owned := live.filter (ownerOf? · == some owner)
  let liveObject (o : AnyObject) : Option Json := owned.find? fun object => (ObjectId.ofJson? object).any (·.sameObject o.id)
  let liveHash (o : AnyObject) : Option (Option String) := do
    guard o.recreates
    return metadataValue? "annotations" hashAnnotation (← liveObject o)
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
      let object ← liveObject o
      guard (o.id.isJob && (condition? object "Failed").isSome || (liveHash o).any (·.any (· != o.hash)))
      return o.id
    unhashed := objects.filter fun o => liveHash o == some none
    taken := (live.filter supplied).filterMap ObjectId.ofJson? |>.filter fun id => desired.any (·.sameObject id) }

def Kubeconfig.args (cluster : Kubeconfig) : Array String :=
  (cluster.path.map (#["--kubeconfig", ·])).getD #[] ++ (cluster.context.map (#["--context", ·])).getD #[]

def Kubeconfig.materialize (cluster : Kubeconfig) : IO Kubeconfig := do
  let some contents := cluster.contents | return cluster
  let directory : System.FilePath := ".lake" / "togepi" / "kubeconfigs"
  IO.FS.createDirAll directory
  let path := directory / s!"{hash contents}.yaml"
  IO.FS.writeFile path contents
  return { cluster with path := some path.toString, contents := none }

def Kubeconfig.kubectl (cluster : Kubeconfig) (args : Array String) (input : String := "") : IO Output :=
  spawn "kubectl" (cluster.args ++ args) input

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
    let problems := (output.stderr.splitOn "\n").filter fun line => !line.isEmpty && !line.startsWith "Warning:"
    IO.eprintln s!"togepi: warning: {"\n".intercalate problems}"
  return output.stdout

def Kubeconfig.managed (cluster : Kubeconfig) : IO (List Json) := do
  let resources := (← cluster.bestEffort #["api-resources", "--verbs=list,delete", "-o", "name"]).splitOn "\n"
    |>.filter (!·.isEmpty)
  let listed ← cluster.bestEffort #["get", ",".intercalate resources, "--all-namespaces",
    "--selector", ownerLabel, "--show-managed-fields", "--output", "json"]
  let supplied ← cluster.bestEffort #["get", "secrets,configmaps", "--all-namespaces", "--selector", suppliedLabel, "--output", "json"]
  match [listed, supplied].mapM fun found => Json.parse found >>= (·.getObjValAs? (List Json) "items") with
  | .ok items => return items.flatten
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
    return (← cluster.kubectl ("diff" :: serverSideArgs).toArray (Json.toYamlDocuments [o.stamped owner (hashed := false)])).exitCode != 0
  return { plan with recreate := plan.recreate ++ changed.map (·.id) }

def Kubeconfig.delete (cluster : Kubeconfig) (objects : List ObjectId) : IO String :=
  if objects.isEmpty then pure "" else
    cluster.run #["delete", "--ignore-not-found", "-f", "-"] (Json.toYamlDocuments (objects.map (·.stub)))

structure Served where
  kind : String
  resource : String
  namespaced : Bool

def Kubeconfig.served (cluster : Kubeconfig) (group version : String) : IO (Option (List Served)) := do
  let path := if group.isEmpty then s!"/api/{version}" else s!"/apis/{group}/{version}"
  let output ← cluster.kubectl #["get", "--raw", path]
  if output.exitCode != 0 then return none
  let some resources := (Json.parse output.stdout >>= (·.getObjValAs? (Array Json) "resources")).toOption | return none
  return some <| resources.toList.filterMap fun resource => do
    let name ← (resource.getObjValAs? String "name").toOption
    guard !(name.contains '/')
    return ⟨← (resource.getObjValAs? String "kind").toOption, name,
      (resource.getObjValAs? Bool "namespaced").toOption.getD false⟩

def Kubeconfig.items (cluster : Kubeconfig) (args : Array String) : IO (List Json) := do
  match Json.parse (← cluster.run (args ++ #["--output", "json"])) >>= (·.getObjValAs? (Array Json) "items") with
  | .ok items => return items.toList
  | .error e => throw <| .userError s!"can't read kubectl output from {cluster}: {e}"

def Kubeconfig.webhooks (cluster : Kubeconfig) : IO (List Webhook) :=
  (·.flatMap webhooksOf) <$> cluster.items #["get", "validatingwebhookconfigurations,mutatingwebhookconfigurations"]

def Kubeconfig.serving (cluster : Kubeconfig) (service : String × String) : IO Bool := do
  let slices ← cluster.items #["get", "endpointslices", "--namespace", service.1,
    "--selector", s!"kubernetes.io/service-name={service.2}"]
  return slices.any fun slice => match slice.getObjValD "endpoints" with
    | .arr endpoints => endpoints.any fun endpoint => (endpoint.getObjValD "conditions").getObjValD "ready" != false
    | _ => false

def Kubeconfig.namespaceLabels (cluster : Kubeconfig) (ns : Namespace) : IO Labels := do
  let output ← cluster.kubectl #["get", "namespace", ns, "--output", "json"]
  return if output.exitCode == 0 then ((Json.parse output.stdout).toOption.map labelsOf).getD [] else []

def Kubeconfig.conversion (cluster : Kubeconfig) (definition : String) : IO (Option (String × String)) := do
  let output ← cluster.kubectl #["get", "customresourcedefinition", definition, "--output", "json"]
  if output.exitCode != 0 then return none
  return (Json.parse output.stdout).toOption.bind conversionService

structure Blocker where
  reason : String
  internal : Bool := false
  bounded : Bool := false

def Kubeconfig.blockers (cluster : Kubeconfig) (owner : String) (objects pending : List AnyObject) :
    IO (List (AnyObject × List Blocker)) := do
  let mut served : List ((String × String) × Option (List Served)) := []
  for o in pending do
    let key := (o.id.gvk.group, o.id.gvk.version)
    unless served.any (·.1 == key) do served := (key, ← cluster.served key.1 key.2) :: served
  let live ← cluster.webhooks
  let mut serving : List ((String × String) × Bool) := []
  for service in (live.filterMap (·.service) ++ pending.flatMap fun o =>
      if isWebhookConfiguration o.json then (webhooksOf o.json).filterMap (·.service) else []).eraseDups do
    serving := (service, ← cluster.serving service) :: serving
  let down (webhook : Webhook) : Option String := do
    let service ← webhook.service
    guard !((serving.lookup service).getD false)
    return s!"webhook {webhook.name} ({service.1}/{service.2} has no ready endpoints)"
  let declared := pending.filter (isWebhookConfiguration ·.json)
  let mut conversions : List (String × Option (String × String)) := []
  let mut result := []
  for o in pending do
    let some resources := (served.lookup (o.id.gvk.group, o.id.gvk.version)).join
      | result := result ++ [(o, [{ reason := s!"API {o.id.gvk.apiVersion} to be served" : Blocker }])]; continue
    let some resource := resources.find? (·.kind == o.id.gvk.kind)
      | result := result ++ [(o, [{ reason := s!"API {o.id.gvk.apiVersion} to serve {o.id.gvk.kind}" : Blocker }])]; continue
    let namespaceLabels ← match o.id.ns with
      | none => pure []
      | some ns => match objects.find? fun n => n.id.isNamespace && n.id.name == ns with
        | some declaration => pure (labelsOf (declaration.stamped owner))
        | none => cluster.namespaceLabels ns
    let admitted : Admitted :=
      { group := o.id.gvk.group, resource := resource.resource, namespaced := resource.namespaced
        labels := labelsOf (o.stamped owner)
        namespaceLabels := namespaceLabels ++ (o.id.ns.map (("kubernetes.io/metadata.name", ·))).toList }
    let definition := s!"{resource.resource}.{o.id.gvk.group}"
    let conversion ← if builtinGroup o.id.gvk.group then pure none else
      match conversions.lookup definition with
      | some known => pure known
      | none => do
        let found ← cluster.conversion definition
        conversions := (definition, found) :: conversions
        pure found
    let converting ← match conversion with
      | none => pure []
      | some service => do
        let up ← match serving.lookup service with
          | some known => pure known
          | none => do
            let found ← cluster.serving service
            serving := (service, found) :: serving
            pure found
        pure (if up then [] else [s!"conversion webhook of {definition} ({service.1}/{service.2} has no ready endpoints)"])
    let own := if isWebhookConfiguration o.json then (webhooksOf o.json).filterMap down else []
    let intercepting := (live.filter (·.intercepts admitted)).filterMap down
    let configurations := declared.filter fun c =>
      c.id != o.id && (webhooksOf c.json).any (·.intercepts admitted)
    result := result ++ [(o, (converting ++ own ++ intercepting).map ({ reason := · })
      ++ configurations.map fun c => { reason := s!"{c.id} to be applied", internal := true })]
  return result

structure Target where
  cluster : Kubeconfig
  objects : List AnyObject
  plan : Plan
  externals : List External := []

def missing (output : Output) : Bool :=
  ["(NotFound)", "no matches for kind", "doesn't have a resource type"].any fun reason => output.stderr.contains reason

def Kubeconfig.find (cluster : Kubeconfig) (args : Array String) (input : String := "") : IO (Option Json) := do
  let output ← (← cluster.materialize).kubectl (#["get", "--ignore-not-found", "--output", "json"] ++ args) input
  unless output.exitCode == 0 || missing output do
    throw <| .userError s!"reading {cluster} failed: {output.stderr.trimAsciiEnd}"
  if output.exitCode != 0 || output.stdout.trimAscii.isEmpty then return none
  return some (← IO.ofExcept (Json.parse output.stdout))

def Kubeconfig.answer (cluster : Kubeconfig) : Question → IO Json
  | .lookup apiVersion kind ns name => do
    let resource := match apiVersion.splitOn "/" with
      | [group, version] => s!"{kind}.{version}.{group}"
      | _ => kind
    let scope := if !ns.isEmpty then #["--namespace", ns] else if name.isEmpty then #["--all-namespaces"] else #[]
    let found ← cluster.find (#[resource] ++ (if name.isEmpty then #[] else #[name]) ++ scope)
    return found.getD (Json.mkObj [])
  | .random bytes => return toJson ((← IO.getRandomBytes bytes.toUSize).foldl (fun number byte => number * 256 + byte.toNat) 0)
  | .time => return toJson (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  | .certificate request => do
    let (certificate, key) ← request.issue
    return Json.mkObj [("Cert", .str certificate), ("Key", .str key)]
  | .privateKey algorithm => return .str (← generatePrivateKey algorithm)

partial def Kubeconfig.render (cluster : Kubeconfig) (chart : Chart) (answers : Array Json := #[]) : IO (List Json) := do
  match chart.render answers with
  | .ok documents => return documents
  | .error (.asks question) => cluster.render chart (answers.push (← cluster.answer question))
  | .error (.failed message) => throw <| .userError s!"{chart.release} on {cluster}: {message}"

def renderedAs (o : AnyObject) (document : Json) : Bool :=
  ObjectId.ofJson? document |>.any fun id =>
    id.gvk == o.id.gvk && id.name == o.id.name && (id.ns.isNone || id.ns == o.id.ns)

def only (found : Json) : Option Json :=
  match found.getObjValAs? (List Json) "items" with
  | .ok items => items.head?
  | .error _ => some found

def Kubeconfig.deployed (cluster : Kubeconfig) (id : ObjectId) : IO (Option Json) :=
  return (← cluster.find #["-f", "-"] (Json.toYamlDocuments [id.stub])).bind only

def Kubeconfig.fetch (cluster : Kubeconfig) (id : ObjectId) : IO (Option Json) := do
  let output ← (← cluster.materialize).kubectl #["get", "-f", "-", "--output", "json"] (Json.toYamlDocuments [id.stub])
  if output.exitCode != 0 then return none
  return (Json.parse output.stdout).toOption.bind only

/-- Marks pods with the values from outside the manifest that they read, so changing one restarts them. -/
def Kubeconfig.fingerprinted (cluster : Kubeconfig) (externals : List External) (o : AnyObject) : IO AnyObject := do
  unless o.restartOnChange do return o
  let live ← ((references o).filter fun id => externals.any (·.id == id)).filterMapM cluster.deployed
  if live.isEmpty then return o
  let identity (object : Json) := ((object.getObjValD "metadata").getObjValD "uid").compress
  return annotateTemplate valuesAnnotation (fingerprint (String.join (live.map fun object => identity object ++ configContents object))) o

def fills (live : String) (pattern : List String) : Bool :=
  match pattern with
  | [] => true
  | first :: rest => live.startsWith first && go (live.drop first.length).toString rest
where
  go (live : String) : List String → Bool
    | [] => live.isEmpty
    | [last] => live.endsWith last
    | next :: rest => match live.splitOn next with
      | _ :: after@(_ :: _) => next.isEmpty || go (next.intercalate after) rest
      | _ => false

def filled (live text : String) : Option String :=
  if fills live (text.splitOn generatedValue) then some live else
  let (lines, others) := (text.splitOn "\n", live.splitOn "\n")
  if lines.length != others.length then none else
    "\n".intercalate <$> (lines.zip others).mapM fun (line, other) =>
      if !line.contains generatedValue then some line
      else if fills other (line.splitOn generatedValue) then some other else none

partial def restored (live json : Json) : Option Json :=
  match json with
  | .obj fields => do
    return Json.mkObj (← fields.toList.mapM fun (key, value) => return (key, ← restored (live.getObjValD key) value))
  | .arr items => do
    return .arr (← items.mapIdxM fun index value => restored ((live.getArrVal? index).toOption.getD .null) value)
  | .str text => if !text.contains generatedValue then some json else live.getStr?.toOption.bind (Json.str <$> filled · text)
  | json => some json

def readableSecret (live : Json) : Json :=
  match live.getObjValD "data", live.getObjValD "kind" with
  | .obj data, .str "Secret" => live.setObjVal! "stringData" <| Json.mkObj <| data.toList.filterMap fun (key, value) => do
      return (key, .str (← String.fromUTF8? (← base64Decode (← value.getStr?.toOption))))
  | _, _ => live

def Kubeconfig.lookup (cluster : Kubeconfig) (objects : List AnyObject) : IO (List AnyObject) := do
  let charts := (objects.filterMap (·.chart)).foldl (fun seen chart => if seen.contains chart then seen else seen ++ [chart]) []
  let mut filled : List (Chart × List (ObjectId × Json)) := []
  for chart in charts do
    let members := objects.filter (·.chart == some chart)
    let fill (source : AnyObject → IO (Option Json)) : IO (List (ObjectId × Json)) := members.filterMapM fun o => do
      return (restored ((← source o).getD .null) o.json).map (o.id, ·)
    let deployed (o : AnyObject) : IO (Option Json) := return (← cluster.deployed o.id).map readableSecret
    let running ← if chart.lookup then pure [] else fill deployed
    if running.length == members.length then filled := (chart, running) :: filled; continue
    let documents ← cluster.render chart
    filled := (chart, ← fill fun o => match documents.find? (renderedAs o) with
      | some document => pure (some document)
      | none => deployed o) :: filled
  let known := filled
  objects.mapM fun o => do
    let some chart := o.chart | return o
    let some json := (known.lookup chart).bind (·.lookup o.id)
      | throw <| .userError s!"{o.id} has values its chart generates, but neither a render on {cluster} nor the cluster has them"
    return { o with json }

def connectionsFile : System.FilePath := "togepi.clusters.yaml"

structure Connections where
  supplied : List (String × Kubeconfig) := []
  context : Option String := none
  clusters : List ClusterNode := []
  settings : List (String × Json) := []
  platforms : List Platform := []

def Connections.access (connections : Connections) (platform : Platform) : Platform.Access :=
  { settings := (connections.settings.lookup platform.name).getD .null }

def Connections.node (connections : Connections) (cluster : Cluster) : ClusterNode :=
  (connections.clusters.find? (·.name == cluster.name)).getD { name := cluster.name }

def Connections.load (context : Option String) : IO Connections := do
  let path := ((← IO.getEnv "TOGEPI_CLUSTERS").map System.FilePath.mk).getD connectionsFile
  unless ← path.pathExists do return { context }
  let documents ← IO.ofExcept ((Yaml.parse (← IO.FS.readFile path) (plainAsText := true)).mapError
    (IO.userError s!"can't read {path}: {·}"))
  let .obj entries := documents.head?.getD (Json.mkObj []) | throw <| .userError s!"{path} should map cluster names to connections"
  let supplied := entries.toList.map fun (name, entry) =>
    let text (field : String) := (entry.getObjValAs? String field).toOption
    (name, { name, context := text "context", path := text "kubeconfig" : Kubeconfig })
  return { supplied, context, settings := entries.toList }

def Connections.reach (connections : Connections) (cluster : Option Cluster) : IO (Option Kubeconfig) :=
  through cluster (connections.clusters.length + 1)
where
  through : Option Cluster → Nat → IO (Option Kubeconfig)
  | none, _ => return some { context := connections.context }
  | some cluster, 0 => throw <| .userError s!"cluster {cluster} is reached through itself"
  | some cluster, fuel + 1 => match connections.node cluster with
    | { connection := .supplied, .. } => match connections.supplied.lookup cluster.name with
      | some kubeconfig => return some kubeconfig
      | none => throw <| .userError s!"there is no connection for cluster {cluster}: add it to {connectionsFile}"
    | { connection := .platform name, .. } => do
      let some platform := connections.platforms.find? (·.name == name)
        | throw <| .userError s!"cluster {cluster} is reached through platform {name}, which the manifest doesn't declare"
      return (← platform.kubeconfig (connections.access platform) cluster.name).map fun contents => { name := cluster.name, contents }
    | { parent := none, .. } => throw <| .userError s!"cluster {cluster} reads its kubeconfig from a Secret but isn't nested in a cluster"
    | { parent := some parent, connection := .stored ns name key, .. } => do
      let some via ← through (some parent) fuel | return none
      let some secret ← via.fetch ⟨⟨"", "v1", "Secret"⟩, name, some ns⟩ | return none
      let some encoded := ((secret.getObjValD "data").getObjValAs? String key).toOption | return none
      let some contents := (base64Decode encoded).bind String.fromUTF8?
        | throw <| .userError s!"Secret {ns}/{name} in {parent} doesn't hold a kubeconfig under {key}"
      return some { name := cluster.name, contents }

def Connections.waitingFor (connections : Connections) (cluster : Cluster) : String :=
  match connections.node cluster with
  | { parent := some parent, connection := .stored ns name key, .. } => s!"Secret {ns}/{name} key {key} in {parent} to reach {cluster}"
  | { connection := .platform name, .. } => s!"platform {name} to serve {cluster}"
  | _ => s!"a connection to {cluster}"

def Kubeconfig.uid (cluster : Kubeconfig) : IO String :=
  return (← cluster.run #["get", "namespace", "kube-system", "--output", "jsonpath={.metadata.uid}"]).trimAscii.toString

def Connections.reachAll (connections : Connections) (clusters : List (Option Cluster)) :
    IO (List (Option Cluster × Kubeconfig) × List String) := do
  if connections.context.isSome && clusters.any (·.isSome) then
    throw <| .userError "--context only applies to manifests without cluster blocks"
  let mut reached := []
  let mut unreachable := []
  let mut seen : List (String × String) := []
  for cluster in clusters do
    let some kubeconfig ← connections.reach cluster
      | unreachable := unreachable ++ cluster.toList.map connections.waitingFor; continue
    let kubeconfig ← kubeconfig.materialize
    if let some cluster := cluster then
      let uid ← kubeconfig.uid
      if let some (other, _) := seen.find? (·.2 == uid) then
        throw <| .userError s!"clusters {other} and {cluster} reach the same cluster: give each name its own connection"
      seen := seen ++ [(cluster.name, uid)]
    reached := reached ++ [(cluster, { kubeconfig with name := cluster.map (·.name) })]
  return (reached, unreachable)

def targetsOf (objects : List AnyObject) (owner : String) (connections : Connections) (prune : Bool)
    (replace : List (Option String × ObjectId) := []) (externals : List External := []) : IO (List Target × List String) := do
  unless validLabelValue owner do
    throw <| .userError s!"{owner} can't be a label value: use at most 63 letters, digits, '-', '_' or '.'"
  let objects := Bundle.ordered objects
  let clusters := Bundle.clusters objects
  let (reached, unreachable) ← connections.reachAll (if clusters.isEmpty then [none] else clusters)
  let mut targets := []
  for (cluster, kubeconfig) in reached do
    let declared := objects.filter (·.cluster == cluster)
    let members ← kubeconfig.lookup declared
    let plan ← kubeconfig.plan owner members
    let replaced := (members.filter fun o =>
      replace.any fun (cluster, id) => cluster == o.cluster.map (·.name) && id.sameObject o.id).map (·.id)
    let outside := externals.filter (·.cluster == cluster)
    let plan := { plan with prune := plan.prune.filter fun id => !outside.any (·.id.sameObject id)
                            recreate := plan.recreate ++ replaced.filter (!plan.recreate.contains ·) }
    targets := targets ++ [{ cluster := kubeconfig, objects := members
                             externals := outside
                             plan := if prune then plan else { plan with prune := [] } : Target }]
  return (targets, unreachable)


structure Resolution where
  objects : List AnyObject
  externals : List External
  waiting : List String
  problems : List String

def Manifest.connect (manifest : Manifest) (connections : Connections) : Connections :=
  { connections with clusters := manifest.clusters, platforms := manifest.platforms }

/-- Values given to this run, which are written once their namespace exists. -/
abbrev Supplied := List (External × List (String × String))

def Supplied.object (objects : List AnyObject) (external : External) (pairs : List (String × String)) : AnyObject :=
  let place := objects.find? fun o => o.id.isNamespace && some o.id.name == external.id.ns && o.cluster == external.cluster
  { id := external.id, json := storing external.id pairs, external := some external, cluster := external.cluster
    stage := (place.map (·.stage)).getD 0 }

def Connections.stored (connections : Connections) (external : External) : IO (Option Json) := do
  match ← connections.reach external.cluster with
  | some kubeconfig => kubeconfig.deployed external.id
  | none => return none

def External.waiting (external : External) (object : Option Json) : List String :=
  let keys := (external.faults object).1
  if object.isSome && !keys.isEmpty then [s!"{external.toLiveObject} to have {", ".intercalate keys}"] else
    let from_ := match external.producers with
      | some producers@(_ :: _) => s!" from {", ".intercalate (producers.map toString)}"
      | _ => ""
    [s!"{external.toLiveObject}{from_}"]

def Manifest.resolve (manifest : Manifest) (connections : Connections) (supplied : Supplied := []) : IO Resolution := do
  let connections := manifest.connect connections
  let externals := manifest.externals
  let mut fetched : List (LiveObject × Option Json) := supplied.map fun (external, pairs) =>
    (external.toLiveObject, some (storing external.id pairs))
  let mut fuel := 0
  repeat
    let known := fetched
    let lookup (live : LiveObject) := (known.find? (·.1 == live)).bind (·.2)
    let unresolved := Deferred.unresolved lookup fuel manifest.deferred
    let missing := (unresolved.flatMap (·.externals)).filter fun external => !known.any (·.1 == external.toLiveObject)
    match missing with
    | [] => if unresolved.any (·.resolve lookup |>.isSome) then fuel := fuel + 1 else break
    | external :: _ => fetched := fetched ++ [(external.toLiveObject, ← connections.stored external)]
  let known := fetched
  let lookup (live : LiveObject) := (known.find? (·.1 == live)).bind (·.2)
  let unresolved := Deferred.unresolved lookup fuel manifest.deferred
  let waiting := unresolved.flatMap fun deferred =>
    (deferred.externals.filter fun external => external.faults (lookup external.toLiveObject) != ([], [])).flatMap fun external =>
      external.waiting (lookup external.toLiveObject)
  let objects := manifest.bundle.objects ++ Deferred.resolveAll lookup fuel manifest.deferred
  let unreadable := externals.flatMap fun external =>
    (external.faults (lookup external.toLiveObject)).2.map (s!"{external.toLiveObject}: {·}")
  let problems := if unresolved.isEmpty then Bundle.problems manifest.clusters objects ++ objects.flatMap (·.unproven) else []
  let given := supplied.map fun (external, pairs) => Supplied.object objects external pairs
  return { objects := given ++ configured (objects.filter (·.external.isNone)), externals, waiting := waiting.eraseDups
           problems := (unreadable ++ problems).eraseDups }

def Resolution.check (resolution : Resolution) : IO Unit :=
  unless resolution.problems.isEmpty do
    throw <| .userError s!"the values in use break the manifest:\n  {"\n  ".intercalate resolution.problems}"

def Target.heading (target : Target) (named : Bool) (output : String) : String :=
  if named && !output.isEmpty then s!"# {target.cluster}\n{output}" else output

def describeWaits (blocked : List (AnyObject × List Blocker)) : List String :=
  blocked.filterMap fun (o, blockers) =>
    if blockers.isEmpty then none else some s!"{o.id} waits for {", ".intercalate (blockers.map (·.reason))}"

/-- Holds objects back until the values they use exist. -/
def Kubeconfig.valueBlockers (cluster : Kubeconfig) (externals : List External) (blocked : List (AnyObject × List Blocker)) :
    IO (List (AnyObject × List Blocker)) := do
  let mut known : List (ObjectId × List Blocker) := []
  let mut result := []
  for (o, blockers) in blocked do
    let mut waits := blockers
    for external in externals.filter fun external => (references o ++ o.dependsOn).contains external.id do
      unless known.any (·.1 == external.id) do
        let live ← cluster.deployed external.id
        let (absent, unreadable) := external.faults live
        unless unreadable.isEmpty do
          throw <| .userError s!"{external.toLiveObject}: {", ".intercalate unreadable}"
        let reasons := if live.isSome && absent.isEmpty then [] else external.waiting live
        known := (external.id, reasons.map ({ reason := · })) :: known
      waits := waits ++ (known.lookup external.id).getD []
    result := result ++ [(o, waits)]
  return result

def Target.diff (target : Target) (owner : String) : IO String := do
  let blocked := (← target.cluster.valueBlockers target.externals
    (← target.cluster.blockers owner target.objects target.objects)).map fun (o, blockers) => (o, blockers.filter (!·.internal))
  let waiting := blocked.filter (!·.2.isEmpty)
  let absent ← (target.objects.filterMap (·.id.ns)).eraseDups.filterM fun ns =>
    return (← target.cluster.kubectl #["get", "namespace", ns]).exitCode != 0
  let created := (target.objects.filter fun o => o.id.ns.any absent.contains).map (·.id)
  let skip := target.plan.recreate ++ waiting.map (·.1.id) ++ created
  let objects ← target.objects.mapM fun o =>
    if skip.contains o.id then pure o else target.cluster.fingerprinted target.externals o
  let output ← target.cluster.kubectl ("diff" :: serverSideArgs).toArray (stampedYaml owner objects skip)
  unless output.exitCode ≤ 1 do
    throw <| .userError s!"kubectl diff failed on {target.cluster}: {output.stderr.trimAsciiEnd}"
  return output.stdout ++ String.join
    ((describeWaits waiting).map (· ++ "\n") ++ created.map (s!"create {·}\n") ++ target.plan.recreate.map (s!"recreate {·}\n")
      ++ target.plan.prune.map (s!"prune {·}\n"))

def waitTimeout : String := "--timeout=5m"
def waitLimit : Nat := 5 * 60 * 1000

def ReadyCheck.args (check : ReadyCheck) (timeout : String) : Array String :=
  match check with
  | .condition name => #["wait", s!"--for=condition={name}", timeout, "-f", "-"]
  | .jsonPath path value => #["wait", s!"--for=jsonpath={path}={value}", timeout, "-f", "-"]
  | .rollout => #["rollout", "status", timeout, "-f", "-"]
  | .complete => #["wait", "--for=condition=Complete", timeout, "-f", "-"]

def Kubeconfig.finished (cluster : Kubeconfig) (id : ObjectId) : IO Bool := do
  let some live ← cluster.fetch id | return false
  if let some failed := condition? live "Failed" then
    let message := (failed.getObjValAs? String "message").toOption.getD "it failed"
    throw <| .userError s!"{id} failed: {message}\n  see kubectl logs --namespace {id.ns.getD "default"} job/{id.name}"
  return (condition? live "Complete").isSome

def Kubeconfig.await (cluster : Kubeconfig) (objects : List AnyObject) : IO String := do
  let (jobs, others) := objects.partition (·.readyCheck? == some .complete)
  let checks := (others.filterMap (·.readyCheck?)).eraseDups
  let output ← String.join <$> checks.mapM fun check => do
    let stubs := Json.toYamlDocuments <| (others.filter (·.readyCheck? == some check)).map (·.id.stub)
    cluster.run (check.args waitTimeout) stubs
  let mut running := jobs
  while !running.isEmpty do
    running ← running.filterM fun job => return !(← cluster.finished job.id)
    unless running.isEmpty do IO.sleep 2000
  return output

def Kubeconfig.ready (cluster : Kubeconfig) (o : AnyObject) : IO Bool := do
  let some check := o.readyCheck? | return true
  if check == .complete then return ← cluster.finished o.id
  return (← cluster.kubectl (check.args "--timeout=1s") (Json.toYamlDocuments [o.id.stub])).exitCode == 0

def Kubeconfig.dependencyBlockers (cluster : Kubeconfig) (objects pending : List AnyObject)
    (blocked : List (AnyObject × List Blocker)) : IO (List (AnyObject × List Blocker)) := do
  let mut known : List (ObjectId × Bool) := []
  let mut result := []
  for (o, blockers) in blocked do
    let mut waits := blockers
    for dependency in o.dependsOn do
      if pending.any (·.id == dependency) then
        waits := waits ++ [{ reason := s!"{dependency} to be applied", internal := true }]
        continue
      let some target := objects.find? (·.id == dependency) | continue
      let ready ← match known.lookup dependency with
        | some ready => pure ready
        | none => do
          let ready ← cluster.ready target
          known := (dependency, ready) :: known
          pure ready
      unless ready do waits := waits ++ [{ reason := s!"{dependency} to be ready", bounded := target.readyCheck? == some .complete }]
    result := result ++ [(o, waits)]
  return result

def Kubeconfig.applyObjects (cluster : Kubeconfig) (owner : String) (objects : List AnyObject) (taken : List ObjectId := []) : IO String := do
  let (given, own) := objects.partition fun o => o.external.isSome || taken.any (·.sameObject o.id)
  let apply (force : List String) (objects : List AnyObject) : IO String :=
    if objects.isEmpty then pure "" else cluster.run ("apply" :: force ++ serverSideArgs).toArray (stampedYaml owner objects)
  return (← apply [] own) ++ (← apply ["--force-conflicts"] given)

def Manifest.diff (manifest : Manifest) (owner : String) (connections : Connections) : IO String := do
  let connections := manifest.connect connections
  let resolution ← manifest.resolve connections
  resolution.check
  let (targets, unreachable) ← targetsOf resolution.objects owner connections resolution.waiting.isEmpty [] resolution.externals
  let named := resolution.objects.any (·.cluster.isSome)
  let platforms ← manifest.platforms.mapM fun platform => do
    let changes ← platform.diff (connections.access platform)
    return if changes.isEmpty then "" else s!"# platform {platform.name}\n" ++ String.join (changes.map (s!"{·}\n"))
  return String.join platforms ++ String.join (← targets.mapM fun target => return target.heading named (← target.diff owner))
    ++ String.join ((resolution.waiting ++ unreachable).map (s!"waiting for {·}\n"))

def applyRound (objects fresh : List AnyObject) (owner : String) (connections : Connections) (prune : Bool)
    (current : IO.Ref (Option Kubeconfig)) (replace : List (Option String × ObjectId))
    (checked : Option (List (Option String × ObjectId))) (externals : List External) :
    IO (List (Option String × ObjectId) × List String) := do
  let (targets, unreachable) ← targetsOf objects owner connections prune replace externals
  let named := objects.any (·.cluster.isSome)
  let isFresh (o : AnyObject) := fresh.any (·.key == o.key)
  let last := (fresh.map (·.stage)).foldl max 0
  let report (target : Target) (output : String) : IO Unit := do
    if output.isEmpty then return
    if named && (← current.get) != some target.cluster then
      IO.println s!"# {target.cluster}"
      current.set (some target.cluster)
    IO.print output
    (← IO.getStdout).flush
  for target in targets do report target (← target.cluster.delete target.plan.recreate)
  for stage in List.range (last + 1) do
    let mut remaining := targets.map fun target => target.objects.filter fun o => o.stage == stage && isFresh o
    let mut started ← IO.monoMsNow
    let mut reported : List String := []
    while remaining.any (!·.isEmpty) do
      let mut progressed := false
      let mut bounded := true
      let mut waits : List (Target × List String) := []
      for (target, index) in targets.zipIdx do
        let pending := remaining[index]!
        if pending.isEmpty then continue
        let blocked ← target.cluster.valueBlockers target.externals (← target.cluster.dependencyBlockers target.objects pending
          (← target.cluster.blockers owner target.objects pending))
        let ready := (blocked.filter (·.2.isEmpty)).map (·.1)
        if ready.isEmpty && blocked.all (·.2.all (·.internal)) then
          throw <| .userError <| s!"objects in {target.cluster} wait on each other:\n  " ++
            "\n  ".intercalate (describeWaits blocked)
        unless ready.isEmpty do
          report target (← target.cluster.applyObjects owner (← ready.mapM (target.cluster.fingerprinted target.externals)) target.plan.taken)
          progressed := true
        remaining := remaining.set index (pending.filter fun o => !ready.any (·.id == o.id))
        waits := waits ++ [(target, describeWaits blocked)]
        bounded := bounded && blocked.all (·.2.all fun blocker => blocker.internal || blocker.bounded)
      if progressed then continue
      let lines := waits.flatMap (·.2)
      if bounded then started ← IO.monoMsNow
      if (← IO.monoMsNow) - started > waitLimit then
        throw <| .userError <| "gave up after 5 minutes:\n  " ++ "\n  ".intercalate lines
      if lines != reported then
        for (target, waiting) in waits do report target (String.join (waiting.map (s!"waiting: {·}\n")))
        reported := lines
      IO.sleep 2000
    if stage < last then
      for target in targets do
        let waiting := target.objects.filter fun o => o.stage == stage && o.readyCheck?.isSome && isFresh o
        report target (String.join (waiting.map (s!"waiting for {·.id}\n")))
        report target (← target.cluster.await waiting)
  for target in targets do
    let allowed := target.plan.prune.filter fun id =>
      checked.all (·.any fun (cluster, other) => cluster == target.cluster.name && other.sameObject id)
    report target (← target.cluster.delete allowed)
    report target <| String.join <| (target.plan.prune.filter (!allowed.contains ·)).map
      (s!"kept {·}: it wasn't there when the apply was checked, so it isn't deleted\n")
  let reached := targets.filterMap (·.cluster.name)
  return ((objects.filter fun o => o.cluster.all (reached.contains ·.name)).map (·.key), unreachable)

def Manifest.apply (manifest : Manifest) (owner : String) (connections : Connections)
    (replace : List (Option String × ObjectId) := []) (checked : Option (List (Option String × ObjectId)) := none)
    (supplied : Supplied := []) : IO String := do
  let connections := manifest.connect connections
  for platform in manifest.platforms do
    let output ← platform.apply (connections.access platform)
    unless output.isEmpty do IO.print s!"# platform {platform.name}\n{output}"
    (← IO.getStdout).flush
  let current ← IO.mkRef (none : Option Kubeconfig)
  let started ← IO.monoMsNow
  let mut applied : List (Option String × ObjectId) := []
  let mut reachable : List String := []
  let mut first := true
  let mut reported : List String := []
  repeat
    let resolution ← manifest.resolve connections supplied
    resolution.check
    let fresh := resolution.objects.filter (!applied.contains ·.key)
    let reaching ← (Bundle.clusters fresh).filterMapM fun cluster => do
      return if (← connections.reach cluster).isSome then cluster.map (·.name) else none
    let mut unreachable := []
    if first || resolution.waiting.isEmpty || reaching.any (!reachable.contains ·) then
      let (done, waiting) ← applyRound resolution.objects fresh owner connections resolution.waiting.isEmpty current
        (if first then replace else []) checked resolution.externals
      applied := (applied ++ done).eraseDups
      reachable := (reachable ++ reaching).eraseDups
      unreachable := waiting
      first := false
    else
      unreachable := (Bundle.clusters fresh).filterMap fun cluster =>
        cluster.filter (!reaching.contains ·.name) |>.map connections.waitingFor
    let waiting := resolution.waiting ++ unreachable
    if waiting.isEmpty then break
    if (← IO.monoMsNow) - started > waitLimit then
      throw <| .userError <| "gave up after 5 minutes waiting for:\n  " ++ "\n  ".intercalate waiting
    if waiting != reported then
      IO.print (String.join (waiting.map (s!"waiting for {·}\n")))
      (← IO.getStdout).flush
      reported := waiting
    IO.sleep 2000
  return ""

end Togepi
