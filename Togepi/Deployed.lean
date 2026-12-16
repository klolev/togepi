module

public import Togepi.Cluster
public import Togepi.Migration
public import Togepi.Core.Decode
public import Togepi.History
public import Togepi.Resolve

@[expose] public section

open Lean (Json toJson)

namespace Togepi

def Manifest.parents (manifest : Manifest) : List (String × String) :=
  manifest.clusters.filterMap fun node => node.parent.map (node.name, ·)

def Manifest.exported (manifest : Manifest) : Json :=
  .arr <| manifest.ordered.toArray.map fun o => Json.mkObj
    [("cluster", Lean.toJson (o.cluster.map (·.name))),
     ("parent", Lean.toJson (o.cluster.bind fun cluster => List.lookup cluster.name manifest.parents)),
     ("object", o.json), ("persistent", o.persistent), ("version", Lean.toJson o.origin)]

namespace Migration

def claimTemplates (cluster : Option String) (id : ObjectId) (statefulSet : Json) : List Entry :=
  let spec := statefulSet.getObjValD "spec"
  let deleted := (spec.getObjValD "persistentVolumeClaimRetentionPolicy").getObjValD "whenDeleted" == Json.str "Delete"
  match spec.getObjValD "volumeClaimTemplates" with
  | .arr templates => templates.toList.filterMap fun template => do
    let name ← ((template.getObjValD "metadata").getObjValAs? String "name").toOption
    return { cluster, id := ⟨⟨"", "v1", "PersistentVolumeClaim"⟩, s!"{name}-{id.name}-*", id.ns⟩, json := template,
             persistent := true, managed := false, owner := if deleted then some (cluster, id.unversioned) else none }
  | _ => []

def withClaims (entry : Entry) : List Entry :=
  entry :: if entry.id.gvk.group == "apps" && entry.id.gvk.kind == "StatefulSet" then
    claimTemplates entry.cluster entry.id entry.json else []

def parentOf (item : Json) : Option (String × String) := do
  return (← (item.getObjValAs? String "cluster").toOption, ← (item.getObjValAs? String "parent").toOption)

def stateOf (exported : Json) : Except String State := do
  let .arr items := exported | throw "expected a list of objects"
  return State.nested (parents := (items.toList.filterMap parentOf).eraseDups) <| items.toList.flatMap fun item =>
    let object := item.getObjValD "object"
    match ObjectId.ofJson? object with
    | none => []
    | some id =>
      withClaims { cluster := (item.getObjValAs? String "cluster").toOption, id, json := object, persistent := item.getObjValD "persistent" == Json.bool true
                   origin := (item.getObjValAs? String "version").toOption }

def stateOfObjects (objects : List AnyObject) (parents : List (String × String) := []) : State :=
  State.nested (parents := parents) <| objects.flatMap fun o => withClaims
    { cluster := o.cluster.map (·.name), id := o.id, json := o.json, persistent := o.persistent
      transitions := o.transitions, prune := o.prune, origin := o.origin }

def stateOfLive (cluster : Option String) (owner : String) (live : List Json) (desired : State) : State :=
  live.flatMap fun object => match ObjectId.ofJson? object with
    | none => []
    | some id =>
      if ownerOf? object != some owner || !appliedByTogepi object then [] else
      match desired.lookup (cluster, id.unversioned) with
      | some _ => desired.filter fun entry =>
          entry.key == (cluster, id.unversioned) || entry.owner == some (cluster, id.unversioned)
      | none => withClaims { cluster, id, json := object
                             persistent := id.gvk.group == "" && id.gvk.kind == "PersistentVolumeClaim" }

def body (object : Json) : Json :=
  match object with
  | .obj fields => .obj (["apiVersion", "kind", "metadata", "status"].foldl (fun fields name => fields.erase name) fields)
  | other => other

def withBody (object body : Json) : Json :=
  ["apiVersion", "kind", "metadata"].foldl (init := body) fun result field => match object.getObjVal? field with
    | .ok value => result.setObjVal! field value
    | .error _ => result

def fieldPath (pointer : String) : String :=
  ".".intercalate (((pointer.splitOn "/").drop 1).map History.unescape)

def webhookConverted (desired : State) (gvk : GVK) : Bool :=
  desired.any fun entry => entry.id.isCustomResourceDefinition && Entry.defines entry.json gvk &&
    ((entry.json.getObjValD "spec").getObjValD "conversion").getObjValD "strategy" == Json.str "Webhook"

structure Prepared where
  deployed : State
  problems : List String := []
  notes : List String := []
  dropped : List ObjectId := []

def prepare (acknowledged : List ObjectId) (deployed desired : State) : Prepared :=
  deployed.foldl (init := { deployed := [] }) fun prepared previous =>
    let keep (entry : Entry) (notes problems : List String := []) (dropped : List ObjectId := []) : Prepared :=
      { prepared with deployed := prepared.deployed ++ [entry], notes := prepared.notes ++ notes
                      problems := prepared.problems ++ problems, dropped := prepared.dropped ++ dropped }
    match desired.lookup previous.key with
    | none => keep previous
    | some entry => match entry.prune with
      | none => keep previous
      | some prune =>
        if previous.id.gvk.version != entry.id.gvk.version && webhookConverted desired entry.id.gvk then
          keep { previous with converted := true }
            [s!"{entry.id} is converted from {previous.id.gvk.apiVersion} by a webhook, so its transition rules and dropped fields aren't checked"]
        else match prune (body previous.json) with
        | .error message => keep previous [] [s!"{entry.id} as deployed doesn't fit the current types: {message}"]
        | .ok pruned =>
          let lost := ((History.diff (body previous.json) pruned).filter (·.getObjValD "op" == Json.str "remove")).filterMap
            fun operation => (operation.getObjValAs? String "path").toOption.map fieldPath
          let read := { previous with json := withBody previous.json pruned }
          let pronoun := if lost.length == 1 then "it" else "them"
          if lost.isEmpty then keep read
          else if acknowledged.any (·.sameObject entry.id) then keep read [] [] [entry.id]
          else keep read [] [s!"{entry.id}: {", ".intercalate lost} {if lost.length == 1 then "is" else "are"} set as deployed \
            but the current types have no place for {pronoun}, so applying drops {pronoun}"]

def changedClaims (deployed manifest : State) (key : Key) : Bool :=
  key.2.gvk.kind == "StatefulSet" && key.2.gvk.group == "apps" &&
    let templates (state : State) := (state.lookup key).map fun entry =>
      (entry.json.getObjValD "spec").getObjValD "volumeClaimTemplates"
    templates deployed != templates manifest

inductive Action where
  | create | update | replace | delete | orphan | await
  deriving BEq

structure Change where
  action : Action
  key : Key
  detail : List String := []

def Change.verb (change : Change) : String :=
  match change.action with
  | .create => "create"
  | .update => "update"
  | .replace => "replace"
  | .delete => "delete"
  | .orphan => "delete, keeping what it owns,"
  | .await => "wait for"

def Change.describe (change : Change) : String :=
  match change.action with
  | .replace => s!"replace {change.key.describe}: {"; ".intercalate change.detail}"
  | .orphan => s!"delete {change.key.describe}, keeping what it owns"
  | _ => s!"{change.verb} {change.key.describe}"

def Change.metadataOnly (change : Change) : Bool :=
  change.action == .update && !change.detail.isEmpty
    && change.detail.all fun field => ["metadata.labels", "metadata.annotations"].any fun metadata =>
      field == metadata || field.startsWith s!"{metadata}."

def changedFields (previous entry : Json) : List String :=
  ((History.diff previous entry).filterMap fun operation => (operation.getObjValAs? String "path").toOption.map fieldPath).eraseDups

def Change.ofStep {policy : Policy} {first second : State} : Step policy first second → Change
  | .create entry .. => ⟨.create, entry.key, []⟩
  | .update entry previous .. => ⟨.update, entry.key, changedFields previous.json entry.json⟩
  | .replace entry previous .. => ⟨.replace, entry.key, previous.changes entry⟩
  | .delete key .. => ⟨.delete, key, []⟩
  | .orphan key .. => ⟨.orphan, key, []⟩
  | .await key .. => ⟨.await, key, []⟩

structure Comparison where
  steps : List Change := []
  replaced : List Key := []
  notes : List String := []
  problems : List String := []
  used : List ObjectId := []
  removed : List Key := []

def compare (acknowledged : List ObjectId) (deployed desired : State) : Comparison :=
  let prepared := prepare acknowledged deployed desired
  match generate { acknowledged } prepared.deployed desired with
  | .error problems => { notes := prepared.notes, problems := prepared.problems ++ problems }
  | .ok plan =>
    let claims := (plan.replaced.filter (changedClaims prepared.deployed desired)).map fun key =>
      s!"{key.2} keeps its existing claims, which don't pick up the new volumeClaimTemplates: resize them separately"
    { steps := plan.steps.toList.map fun ⟨_, _, step⟩ => Change.ofStep step, replaced := plan.replaced, notes := prepared.notes ++ claims, problems := prepared.problems
      used := plan.removed.flatMap (fun key => (prepared.deployed.cascade key).map (·.id)) ++ prepared.dropped
      removed := plan.removed.flatMap (fun key => (prepared.deployed.cascade key).map (·.key))
        ++ plan.steps.toList.filterMap fun ⟨_, _, step⟩ => match step with
          | .orphan key .. => some key
          | _ => none }

end Migration

def gitOutput (args : Array String) (directory : Option System.FilePath := none) : IO (Option String) := do
  let output ← IO.Process.output { cmd := "git", args, cwd := directory }
  return if output.exitCode == 0 then some output.stdout.trimAscii.toString else none

def git (args : Array String) (directory : Option System.FilePath := none) : IO String := do
  let output ← IO.Process.output { cmd := "git", args, cwd := directory }
  unless output.exitCode == 0 do
    throw <| .userError s!"git {" ".intercalate args.toList} failed: {output.stderr.trimAsciiEnd}"
  return output.stdout.trimAscii.toString

structure Repository where
  root : System.FilePath
  project : String
  head : String
  clean : Bool

def Repository.current : IO (Option Repository) := do
  let some root ← gitOutput #["rev-parse", "--show-toplevel"] | return none
  let tracked ← ["lakefile.toml", "lakefile.lean"].anyM fun file => do
    return (← gitOutput #["ls-files", "--error-unmatch", file]).isSome
  unless tracked do return none
  let some head ← gitOutput #["rev-parse", "HEAD"] | return none
  let status ← git #["status", "--porcelain"]
  return some ⟨root, ← git #["rev-parse", "--show-prefix"], head, status.isEmpty⟩

def recordName (owner : String) : String := s!"togepi-deployed-{owner.toLower.map fun c => if c == '_' then '-' else c}"

def Kubeconfig.query (cluster : Kubeconfig) (args : Array String) : IO String := do
  let output ← (← cluster.materialize).kubectl args
  unless output.exitCode == 0 do
    throw <| .userError s!"can't read what's deployed on {cluster}: {output.stderr.trimAsciiEnd}"
  return output.stdout.trimAscii.toString

def Kubeconfig.recordedCommit (cluster : Kubeconfig) (owner : String) : IO (Option String) := do
  let output ← cluster.query #["get", "configmap", recordName owner, "--namespace", "kube-system", "--ignore-not-found",
    "--output", "jsonpath=commit:{.data.commit} cluster:{.data.cluster}"]
  let some recorded := output.dropPrefix? "commit:" | return none
  let [commit, name] := recorded.toString.splitOn " cluster:" | return some recorded.toString
  if !name.isEmpty && some name != cluster.name then
    throw <| .userError s!"the connection for {cluster} reaches the cluster recorded as {name}: fix its connection"
  return some commit

def Kubeconfig.recordedCommits (cluster : Kubeconfig) : IO (List (String × String)) := do
  let output ← cluster.query #["get", "configmaps", "--namespace", "kube-system",
    "--output", "jsonpath={range .items[*]}{.metadata.name}={.data.commit}{\"\\n\"}{end}"]
  return (output.splitOn "\n").filterMap fun line => match line.splitOn "=" with
    | [name, commit] => if name.startsWith "togepi-deployed-" then some (name, commit) else none
    | _ => none

def Kubeconfig.record (cluster : Kubeconfig) (owner commit : String) : IO Unit := do
  let record := Json.mkObj
    [ ("apiVersion", "v1"), ("kind", "ConfigMap")
    , ("metadata", Json.mkObj [("name", toJson (recordName owner)), ("namespace", "kube-system")])
    , ("data", Json.mkObj [("manifest", toJson owner), ("commit", toJson commit), ("cluster", toJson (cluster.name.getD ""))]) ]
  discard <| (← cluster.materialize).run ("apply" :: "--force-conflicts" :: serverSideArgs).toArray (Json.toYamlDocuments [record])

def available (commit : String) : IO Bool :=
  return (← gitOutput #["cat-file", "-e", s!"{commit}^\{commit}"]).isSome

def cacheRoot : IO System.FilePath := do
  let base := (← IO.getEnv "XDG_CACHE_HOME").map System.FilePath.mk |>.getD ((← IO.getEnv "HOME").getD "." / ".cache")
  return base / "togepi"

def commonDirectory (directory : Option System.FilePath := none) : IO (Option System.FilePath) := do
  let some common ← gitOutput #["rev-parse", "--path-format=absolute", "--git-common-dir"] directory | return none
  return some (← IO.FS.realPath common)

def Repository.checkout (repository : Repository) (worktree : System.FilePath) (commit : String) : IO Unit := do
  let lake := worktree / repository.project / ".lake"
  if (← worktree.pathExists) && (← commonDirectory worktree) == (← commonDirectory) then
    discard <| git #["checkout", "--quiet", "--detach", "--force", commit] worktree
    return
  let kept := worktree.withExtension "lake"
  if ← kept.pathExists then IO.FS.removeDirAll kept
  if ← lake.pathExists then IO.FS.rename lake kept
  if ← worktree.pathExists then IO.FS.removeDirAll worktree
  discard <| git #["worktree", "prune"]
  discard <| git #["worktree", "add", "--detach", "--force", worktree.toString, commit]
  if ← kept.pathExists then
    IO.FS.rename kept lake
  else if ← System.FilePath.pathExists (".lake" / "packages") then
    IO.FS.createDirAll lake
    discard <| IO.Process.output { cmd := "cp", args := #["-R", ((".lake" : System.FilePath) / "packages").toString, lake.toString] }

def generateVendor (project : System.FilePath) (commit : String) : IO Unit := do
  let lock := project / "togepi.lock"
  let marker := project / ".lake" / "togepi" / "generated.commit"
  let locked ← if ← lock.pathExists then IO.FS.readFile lock else pure ""
  let generated ← if ← marker.pathExists then IO.FS.readFile marker else pure ""
  if generated == commit && (← (project / "Vendor.lean").pathExists) then return
  if locked.isEmpty then
    if ← (project / "Vendor").pathExists then IO.FS.removeDirAll (project / "Vendor")
    IO.FS.writeFile (project / "Vendor.lean") ""
  else
    let current ← if ← System.FilePath.pathExists "togepi.lock" then IO.FS.readFile "togepi.lock" else pure ""
    let some source := lockSource locked <|> lockSource current
      | throw <| .userError s!"togepi.lock at {commit.take 12} doesn't name the Dependencies it locks: run togepi update"
    let artifacts := (".lake" : System.FilePath) / "togepi" / "artifacts"
    if (← artifacts.pathExists) && !(← (project / artifacts).pathExists) then
      IO.FS.createDirAll (project / ".lake" / "togepi")
      discard <| IO.Process.output { cmd := "cp", args := #["-R", artifacts.toString, (project / artifacts).toString] }
    discard <| IO.Process.output { cmd := "lake", args := #["build"], cwd := project }
    let output ← IO.Process.output { cmd := "lake", args := #["exe", "togepi", "generate", source], cwd := project }
    unless output.exitCode == 0 do
      throw <| .userError s!"can't generate Vendor/ at {commit.take 12}: {output.stderr.trimAsciiEnd}"
  IO.FS.createDirAll (project / ".lake" / "togepi")
  IO.FS.writeFile marker commit

def exportedAt (repository : Repository) (commit owner : String) : IO Json := do
  let root ← cacheRoot
  let exported := root / "exports" / commit / repository.project / s!"{owner}.json"
  if ← exported.pathExists then
    if let .ok json := Json.parse (← IO.FS.readFile exported) then return json
  let builds := root / "builds"
  IO.FS.createDirAll builds
  let key := toString (hash repository.root.toString)
  let lock ← IO.FS.Handle.mk (builds / s!"{key}.lock") .write
  lock.lock
  try
    let worktree := builds / key
    let project := worktree / repository.project
    IO.eprintln s!"building {owner} at {commit.take 12}"
    repository.checkout worktree commit
    generateVendor project commit
    let build ← IO.Process.output { cmd := "lake", args := #["build"], cwd := project }
    unless build.exitCode == 0 do
      throw <| .userError s!"can't build {commit.take 12}:\n{build.stdout.trimAsciiEnd}"
    let output ← IO.Process.output { cmd := "lake", args := #["exe", "togepi", "export", owner, "--json"], cwd := project }
    unless output.exitCode == 0 do
      throw <| .userError s!"can't export {owner} at {commit.take 12}: {output.stderr.trimAsciiEnd}"
    let json ← IO.ofExcept (Json.parse output.stdout)
    if let some parent := exported.parent then IO.FS.createDirAll parent
    IO.FS.writeFile exported output.stdout
    return json
  finally
    lock.unlock

def Migration.compareRecorded (acknowledged : List ObjectId) (recorded desired : Migration.State) (clusters : List (Option String)) :
    Migration.Comparison :=
  open Migration in
  let declared := clusters.filterMap id
  let within (state : State) := state.filter (clusters.contains ·.cluster)
  let deployed := recorded.moved desired declared
  let undeclared := (deployed.filter fun entry => !(entry.cluster.all declared.contains)
    && (entry.owner.all fun owner => clusters.contains owner.1)).map ({ · with managed := false })
  let comparison := compare acknowledged (within deployed ++ undeclared) (within desired)
  let left := (undeclared.filterMap (·.cluster)).eraseDups.filter fun name =>
    !deployed.any (·.id == ⟨clusterKind, name, none⟩)
  let notes := recorded.moves desired declared ++ left.map (s!"{·} is no longer in the manifest, so its objects are left as they are")
  { comparison with notes := comparison.notes ++ notes }

structure Planned where
  between : Option (String × Option String) := none
  compared : List (String × String) := []
  steps : List Migration.Change := []
  removed : List Migration.Key := []
  replaced : List Migration.Key := []
  notes : List String := []
  problems : List String := []

def Planned.add (planned : Planned) (compared : List (String × String)) (comparison : Migration.Comparison) : Planned :=
  { planned with
    compared := planned.compared ++ compared, steps := planned.steps ++ comparison.steps
    removed := planned.removed ++ comparison.removed
    replaced := planned.replaced ++ comparison.replaced, notes := planned.notes ++ comparison.notes
    problems := planned.problems ++ comparison.problems }

def Planned.report (planned : Planned) : String :=
  let compared := planned.compared.map fun (cluster, deployed) => s!"{cluster} {deployed}"
  (match planned.between with
    | some (base, tip) => s!"comparing {base.take 12} with {(tip.map (·.take 12 |>.toString)).getD "the working tree"}\n"
      ++ if planned.steps.isEmpty && planned.notes.isEmpty && planned.problems.isEmpty then "no changes\n" else ""
    | none => if compared.isEmpty then "" else s!"compared with what's deployed: {", ".intercalate compared}\n")
    ++ String.join (planned.steps.map (s!"{·.describe}\n")) ++ String.join (planned.notes.map (s!"note: {·}\n"))
    ++ String.join (planned.problems.map (s!"refused: {·}\n"))

def Migration.Key.object (key : Migration.Key) : String :=
  if key.2.gvk == Migration.clusterKind then s!"cluster {key.2.name}" else toString key.2

def Migration.Change.markdown (change : Migration.Change) : String :=
  let fields := change.detail.take 6 |>.map (s!"`{·}`")
  let more := if change.detail.length > 6 then [s!"{change.detail.length - 6} more"] else []
  let detail := match change.action with
    | .update => if fields.isEmpty then "" else s!": {", ".intercalate (fields ++ more)}"
    | .replace => s!", because {"; ".intercalate change.detail}"
    | _ => ""
  s!"- **{change.verb}** {change.key.object}{detail}\n"

def Planned.markdown (planned : Planned) (manifest : String) : String := Id.run do
  let mut text := s!"### togepi plan for `{manifest}`\n\n"
  match planned.between with
  | some (base, tip) =>
    text := text ++ s!"Comparing `{base.take 12}` with {(tip.map (s!"`{·.take 12}`")).getD "the working tree"}.\n\n"
  | none => unless planned.compared.isEmpty do
    let compared := planned.compared.map fun (cluster, deployed) => s!"{cluster} {deployed}"
    text := text ++ s!"Compared with what's deployed: {", ".intercalate compared}.\n\n"
  unless planned.problems.isEmpty do
    text := text ++ "> [!CAUTION]\n> This plan is refused, so it can't be applied:\n"
      ++ String.join (planned.problems.map (s!"> - {·}\n")) ++ "\n"
  let clusters := (planned.steps.map (·.key.1)).eraseDups
  for cluster in clusters do
    let changes := planned.steps.filter (·.key.1 == cluster)
    let (quiet, loud) := changes.partition (·.metadataOnly)
    if let some cluster := cluster then text := text ++ s!"#### {cluster}\n\n"
    text := text ++ String.join (loud.map (·.markdown))
    unless quiet.isEmpty do
      let count := if quiet.length == 1 then "1 update only changes" else s!"{quiet.length} updates only change"
      text := text ++ (if loud.isEmpty then "" else "\n") ++ s!"<details><summary>{count} labels or annotations</summary>\n\n"
        ++ String.join (quiet.map (·.markdown)) ++ "\n</details>\n"
    text := text ++ "\n"
  unless planned.notes.isEmpty do
    text := text ++ "> [!NOTE]\n" ++ String.join (planned.notes.map (s!"> - {·}\n")) ++ "\n"
  if planned.steps.isEmpty && planned.problems.isEmpty && planned.notes.isEmpty then text := text ++ "No changes.\n"
  return text

def Manifest.targets (manifest : Manifest) (resolved : List AnyObject := []) : List (Option Cluster) :=
  match (manifest.clusters.map (fun node => ({ name := node.name } : Cluster)) ++ resolved.filterMap (·.cluster)).eraseDups with
  | [] => [none]
  | clusters => clusters.map some

def Manifest.unplanned (manifest : Manifest) : List String :=
  (manifest.deferred.flatMap (·.read.reads)).eraseDups.map toString

def Manifest.plan (manifest : Manifest) (owner : String) (connections : Connections) (against : Option String) :
    IO Planned := do
  let some repository ← Repository.current
    | throw <| .userError "this project isn't committed to git, so there is no deployed commit to compare with"
  let connections := manifest.connect connections
  let mut planned : Planned := {}
  let mut targets : List (Option String × String × Option Kubeconfig × Option String) := []
  let mut objects := manifest.ordered
  if let some revision := against then
    let commit ← git #["rev-parse", "--verify", s!"{revision}^\{commit}"]
    targets := manifest.targets.map fun cluster =>
      (cluster.map (·.name), (cluster.map toString).getD "the current context", none, some commit)
    unless manifest.deferred.isEmpty do
      let note := s!"what this manifest declares after reading {", ".intercalate manifest.unplanned} isn't planned"
      planned := { planned with notes := planned.notes ++ [note] }
  else
    let resolution ← manifest.resolve connections
    let (reached, unreachable) ← connections.reachAll (manifest.targets resolution.objects)
    objects := Bundle.ordered resolution.objects
    let notes := unreachable.map (s!"waiting for {·}, so that cluster isn't planned")
      ++ resolution.waiting.map (s!"waiting for {·}, so what depends on it isn't planned")
    planned := { planned with notes := planned.notes ++ notes }
    for (cluster, kubeconfig) in reached do
      targets := targets ++ [(cluster.map (·.name), toString kubeconfig, some kubeconfig, ← kubeconfig.recordedCommit owner)]
  let desired := Migration.stateOfObjects objects manifest.parents
  let recordings := (targets.filterMap (·.2.2.2)).eraseDups
  if recordings.length > 1 then
    let recorded := targets.filterMap fun (_, cluster, _, commit) => commit.map fun commit =>
      s!"{cluster} records {if commit.isEmpty then "uncommitted changes" else (commit.take 12).toString}"
    return { planned with problems := planned.problems ++
      [s!"{", ".intercalate recorded}: the last apply didn't finish recording, so apply with --against <revision>"] }
  let mut used := []
  let mut checked := 0
  for (key, cluster, kubeconfig, commit) in targets do
    match commit, kubeconfig with
    | none, some kubeconfig | some "", some kubeconfig =>
      let within := desired.filter (·.cluster == key)
      let live := Migration.stateOfLive key owner (← kubeconfig.managed) within
      if live.isEmpty then
        planned := { planned with compared := planned.compared ++ [(cluster, "has nothing yet")] }
        checked := checked + 1
        continue
      let comparison := Migration.compare manifest.acknowledged live within
      let reason := if commit.isNone then "has no record of the commit it runs" else "was last applied from uncommitted changes"
      planned := planned.add [(cluster, "from its live objects")] { comparison with notes :=
        s!"{cluster} {reason}, so deletions are checked against its live objects but changes aren't: \
           apply with --against <revision> if you know what it runs" :: comparison.notes }
      used := used ++ comparison.used
      checked := checked + 1
    | some commit, _ => unless ← available commit do
      planned := { planned with problems := planned.problems ++
        [s!"{cluster} runs {commit.take 12}, which isn't in this repository: fetch it, or apply with --against <revision>"] }
    | none, none => pure ()
  if let some commit := recordings.head? then
    if !commit.isEmpty && (← available commit) then
      let group := targets.filter (·.2.2.2 == some commit)
      let recorded ← IO.ofExcept (Migration.stateOf (← exportedAt repository commit owner))
      let comparison := Migration.compareRecorded manifest.acknowledged recorded desired (group.map (·.1))
      planned := planned.add (group.map fun (_, cluster, _) => (cluster, s!"at {commit.take 12}")) comparison
      used := used ++ comparison.used
      checked := checked + group.length
  if checked == targets.length then
    let unused := manifest.acknowledged.filter fun id => !used.any (·.sameObject id)
    let notes := unused.map (s!"{·} is acknowledged but nothing deletes it or drops its fields: remove the acknowledgement")
    planned := { planned with notes := planned.notes ++ notes }
  return planned

def Manifest.checkDeletions (manifest : Manifest) (owner : String) (connections : Connections) (expected : List Migration.Key) :
    IO (List (Option String × ObjectId) × List String × List String) := do
  let connections := manifest.connect connections
  let (targets, _) ← targetsOf (← manifest.resolve connections).objects owner connections true
  let mut checked := []
  let mut notes := []
  let mut problems := []
  for target in targets do
    let cluster := target.cluster.name
    let live := Migration.stateOfLive cluster owner (← target.cluster.managed) []
    for id in target.plan.prune do
      let key : Migration.Key := (cluster, id.unversioned)
      checked := checked ++ [(cluster, id)]
      if expected.contains key then continue
      let records := s!"the commit {target.cluster} records"
      let found := s!"{key.describe} isn't in {records}, but it's live and no longer declared"
      match live.lost key { acknowledged := manifest.acknowledged } with
      | [] => notes := notes ++ [s!"{found}, so the apply deletes it"]
      | lost =>
        let loss := if lost == [key] then "it holds data" else s!"deleting it {Migration.describeLoss lost}"
        problems := problems ++ [s!"{found}, and {loss}: declare it again, or acknowledge the loss"]
  return (checked, notes, problems)

def Manifest.deploy (manifest : Manifest) (owner : String) (connections : Connections) (against : Option String := none) :
    IO String := do
  let some repository ← Repository.current | manifest.apply owner connections
  let planned ← manifest.plan owner connections against
  unless planned.notes.isEmpty && planned.problems.isEmpty && planned.replaced.isEmpty do IO.print planned.report
  unless planned.problems.isEmpty do throw <| .userError "the plan was refused; nothing was applied"
  let (checked, notes, problems) ← manifest.checkDeletions owner connections planned.removed
  IO.print (String.join (notes.map (s!"note: {·}\n")) ++ String.join (problems.map (s!"refused: {·}\n")))
  unless problems.isEmpty do throw <| .userError "the live clusters don't match what they record; nothing was applied"
  let output ← manifest.apply owner connections planned.replaced (some checked)
  let commit := if repository.clean then repository.head else ""
  let connections := manifest.connect connections
  let (reached, _) ← connections.reachAll (manifest.targets (← manifest.resolve connections).objects)
  for (_, cluster) in reached do cluster.record owner commit
  unless repository.clean do IO.println "the working tree has uncommitted changes, so the next plan can't check against this apply"
  return output

def revision (name : String) : IO String := do
  let some commit ← gitOutput #["rev-parse", "--verify", "--quiet", s!"{name}^\{commit}"]
    | throw <| .userError s!"{name} isn't a commit in this repository"
  return commit

def revisions (named : List String) : IO (String × Option String) := do
  let orHead (name : String) := if name.isEmpty then "HEAD" else name
  match named with
  | [] => return (← revision "HEAD", none)
  | [range] => match range.splitOn "..." with
    | [base, tip] =>
      let some merged ← gitOutput #["merge-base", ← revision (orHead base), ← revision (orHead tip)]
        | throw <| .userError s!"{orHead base} and {orHead tip} share no history"
      return (merged, some (← revision (orHead tip)))
    | _ => match range.splitOn ".." with
      | [base, tip] => return (← revision (orHead base), some (← revision (orHead tip)))
      | _ => return (← revision range, none)
  | [base, tip] => return (← revision base, some (← revision tip))
  | _ => throw <| .userError "plan compares at most two revisions"

def Manifest.planBetween (manifest : Manifest) (owner : String) (named : List String) : IO Planned := do
  let some repository ← Repository.current
    | throw <| .userError "this project isn't committed to git, so there is nothing to compare with"
  let (base, tip) ← revisions named
  let recorded ← IO.ofExcept (Migration.stateOf (← exportedAt repository base owner))
  let built := tip.all (repository.clean && · == repository.head)
  let (desired, notes) ← match tip.filter (fun _ => !built) with
    | some tip => pure ((← IO.ofExcept (Migration.stateOf (← exportedAt repository tip owner))), [])
    | none => pure (Migration.stateOfObjects manifest.ordered manifest.parents,
        if manifest.deferred.isEmpty then [] else
          [s!"what this manifest declares after reading {", ".intercalate manifest.unplanned} isn't planned"])
  let clusters := (desired.map (·.cluster) ++ (recorded.filter (·.cluster.isNone)).map (·.cluster)).eraseDups
  let comparison := Migration.compareRecorded manifest.acknowledged recorded desired clusters
  return ({ between := some (base, tip), notes } : Planned).add [] comparison

end Togepi
