module

public import Togepi.Cluster
public import Togepi.Migration
public import Togepi.Core.Decode
public import Togepi.History

@[expose] public section

open Lean (Json toJson)

namespace Togepi

def Kubeconfig.identityJson (cluster : Kubeconfig) : Json :=
  compactObject [("context", Lean.toJson cluster.context), ("path", Lean.toJson cluster.path), ("name", Lean.toJson cluster.name)]

def Kubeconfig.ofJson (json : Json) : Kubeconfig :=
  let text (field : String) := (json.getObjValAs? String field).toOption
  { context := text "context", path := text "path", name := text "name" }

def Manifest.exported (manifest : Manifest) : Json :=
  .arr <| manifest.ordered.toArray.map fun o => Json.mkObj
    [("cluster", (o.cluster.map (·.identityJson)).getD .null), ("object", o.json), ("persistent", o.persistent),
     ("version", Lean.toJson o.origin)]

namespace Migration

def claimTemplates (cluster : Option Kubeconfig) (id : ObjectId) (statefulSet : Json) : List Entry :=
  let spec := statefulSet.getObjValD "spec"
  let deleted := (spec.getObjValD "persistentVolumeClaimRetentionPolicy").getObjValD "whenDeleted" == Json.str "Delete"
  match spec.getObjValD "volumeClaimTemplates" with
  | .arr templates => templates.toList.filterMap fun template => do
    let name ← ((template.getObjValD "metadata").getObjValAs? String "name").toOption
    return { cluster, id := ⟨⟨"", "v1", "PersistentVolumeClaim"⟩, s!"{name}-{id.name}-*", id.ns⟩, json := template,
             persistent := true, managed := false, owner := if deleted then some id else none }
  | _ => []

def withClaims (entry : Entry) : List Entry :=
  entry :: if entry.id.gvk.group == "apps" && entry.id.gvk.kind == "StatefulSet" then
    claimTemplates entry.cluster entry.id entry.json else []

def stateOf (exported : Json) : Except String State := do
  let .arr items := exported | throw "expected a list of objects"
  return items.toList.flatMap fun item =>
    let object := item.getObjValD "object"
    match ObjectId.ofJson? object with
    | none => []
    | some id =>
      let cluster := match item.getObjValD "cluster" with
        | .null => none
        | json => some (Kubeconfig.ofJson json)
      withClaims { cluster, id, json := object, persistent := item.getObjValD "persistent" == Json.bool true
                   origin := (item.getObjValAs? String "version").toOption }

def stateOfObjects (objects : List AnyObject) : State :=
  objects.flatMap fun o => withClaims
    { cluster := o.cluster.map (·.identity), id := o.id, json := o.json, persistent := o.persistent
      transitions := o.transitions, prune := o.prune, origin := o.origin }

def stateOfLive (cluster : Option Kubeconfig) (owner : String) (live : List Json) (desired : State) : State :=
  live.flatMap fun object => match ObjectId.ofJson? object with
    | none => []
    | some id =>
      if ownerOf? object != some owner || !appliedByTogepi object then [] else
      match desired.lookup (cluster, id.unversioned) with
      | some _ => desired.filter fun entry =>
          entry.key == (cluster, id.unversioned) || (entry.cluster == cluster && entry.owner.any (·.sameObject id))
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

structure Comparison where
  steps : List String := []
  replaced : List Key := []
  notes : List String := []
  problems : List String := []
  used : List ObjectId := []

def compare (acknowledged : List ObjectId) (deployed desired : State) : Comparison :=
  let prepared := prepare acknowledged deployed desired
  match generate { acknowledged } prepared.deployed desired with
  | .error problems => { notes := prepared.notes, problems := prepared.problems ++ problems }
  | .ok plan =>
    let claims := (plan.replaced.filter (changedClaims prepared.deployed desired)).map fun key =>
      s!"{key.2} keeps its existing claims, which don't pick up the new volumeClaimTemplates: resize them separately"
    { steps := plan.describe, replaced := plan.replaced, notes := prepared.notes ++ claims, problems := prepared.problems
      used := plan.removed.flatMap (fun key => (prepared.deployed.cascade key).map (·.id)) ++ prepared.dropped }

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

def deployedRef (commit : String) : String := s!"refs/togepi/deployed/{commit}"

def recordName (owner : String) : String := s!"togepi-deployed-{owner.toLower.map fun c => if c == '_' then '-' else c}"

def Kubeconfig.query (cluster : Kubeconfig) (args : Array String) : IO String := do
  let output ← (← cluster.materialize).kubectl args
  unless output.exitCode == 0 do
    throw <| .userError s!"can't read what's deployed on {cluster}: {output.stderr.trimAsciiEnd}"
  return output.stdout.trimAscii.toString

def Kubeconfig.recordedCommit (cluster : Kubeconfig) (owner : String) : IO (Option String) := do
  let output ← cluster.query #["get", "configmap", recordName owner, "--namespace", "kube-system", "--ignore-not-found",
    "--output", "jsonpath=commit:{.data.commit}"]
  return output.dropPrefix? "commit:" |>.map (·.toString)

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
    , ("data", Json.mkObj [("manifest", toJson owner), ("commit", toJson commit)]) ]
  discard <| (← cluster.materialize).run ("apply" :: "--force-conflicts" :: serverSideArgs).toArray (Json.toYamlDocuments [record])

def remote : IO (Option String) := do
  if let some upstream ← gitOutput #["rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{upstream}"] then
    if let some name := (upstream.splitOn "/").head? then return some name
  match ((← gitOutput #["remote"]).getD "").splitOn "\n" |>.filter (!·.isEmpty) with
  | [only] => return some only
  | _ => return none

def fetchDeployed : IO Unit := do
  let some remote ← remote | return
  discard <| gitOutput #["fetch", "--quiet", remote, "+refs/togepi/deployed/*:refs/togepi/deployed/*"]

def keepDeployed (commit : String) : IO Unit := do
  let ref := deployedRef commit
  discard <| git #["update-ref", ref, commit]
  let some remote ← remote | return
  if (← gitOutput #["push", "--quiet", remote, s!"+{ref}:{ref}"]).isNone then
    IO.eprintln s!"togepi: warning: couldn't push {ref} to {remote}; other clones can't plan against this deploy until it's pushed"

def available (commit : String) : IO Bool :=
  return (← gitOutput #["cat-file", "-e", s!"{commit}^\{commit}"]).isSome

def exportedAt (repository : Repository) (commit owner : String) : IO Json := do
  let cache := (← IO.getEnv "XDG_CACHE_HOME").map System.FilePath.mk |>.getD ((← IO.getEnv "HOME").getD "." / ".cache")
  let worktree := cache / "togepi" / "deployed" / toString (hash repository.root.toString) / commit
  let project := worktree / repository.project
  let exported := project / ".lake" / "togepi" / s!"{owner}.json"
  if ← exported.pathExists then
    if let .ok json := Json.parse (← IO.FS.readFile exported) then return json
  unless ← worktree.pathExists do
    discard <| git #["worktree", "add", "--detach", worktree.toString, commit]
    let packages : System.FilePath := ".lake" / "packages"
    if ← packages.pathExists then
      IO.FS.createDirAll (project / ".lake")
      discard <| IO.Process.output { cmd := "cp", args := #["-R", packages.toString, (project / ".lake").toString] }
  IO.println s!"building {owner} as deployed at {commit.take 12}"
  (← IO.getStdout).flush
  let build ← IO.Process.output { cmd := "lake", args := #["build"], cwd := project }
  unless build.exitCode == 0 do
    throw <| .userError s!"can't build the deployed commit {commit.take 12}:\n{build.stdout.trimAsciiEnd}"
  let output ← IO.Process.output { cmd := "lake", args := #["exe", "togepi", "export", owner, "--json"], cwd := project }
  unless output.exitCode == 0 do
    throw <| .userError s!"can't export {owner} at {commit.take 12}: {output.stderr.trimAsciiEnd}"
  let json ← IO.ofExcept (Json.parse output.stdout)
  IO.FS.createDirAll (project / ".lake" / "togepi")
  IO.FS.writeFile exported output.stdout
  return json

structure Planned where
  compared : List (String × String) := []
  steps : List String := []
  replaced : List Migration.Key := []
  notes : List String := []
  problems : List String := []

def Planned.add (planned : Planned) (compared : List (String × String)) (comparison : Migration.Comparison) : Planned :=
  { compared := planned.compared ++ compared, steps := planned.steps ++ comparison.steps
    replaced := planned.replaced ++ comparison.replaced, notes := planned.notes ++ comparison.notes
    problems := planned.problems ++ comparison.problems }

def Planned.report (planned : Planned) : String :=
  let compared := planned.compared.map fun (cluster, deployed) => s!"{cluster} {deployed}"
  (if compared.isEmpty then "" else s!"compared with what's deployed: {", ".intercalate compared}\n")
    ++ String.join (planned.steps.map (s!"{·}\n")) ++ String.join (planned.notes.map (s!"note: {·}\n"))
    ++ String.join (planned.problems.map (s!"refused: {·}\n"))

def Manifest.targets (manifest : Manifest) (context : Option String) : List (Option Kubeconfig × Kubeconfig) :=
  match Bundle.clusters manifest.bundle.objects with
  | [] => [(none, { context })]
  | clusters => (clusters.map fun cluster => (cluster.map (·.identity), cluster.getD { context })).eraseDups

def Manifest.plan (manifest : Manifest) (owner : String) (context : Option String) (against : Option String) :
    IO Planned := do
  let some repository ← Repository.current
    | throw <| .userError "this project isn't committed to git, so there is no deployed commit to compare with"
  let targets ← (manifest.targets context).mapM fun (key, cluster) => do
    match against with
    | some revision => return (key, cluster, some (← git #["rev-parse", "--verify", s!"{revision}^\{commit}"]))
    | none => return (key, cluster, ← cluster.recordedCommit owner)
  if against.isNone then fetchDeployed
  let desired := Migration.stateOfObjects manifest.ordered
  let mut planned : Planned := {}
  let mut used := []
  let mut checked := 0
  for (key, cluster, commit) in targets do
    match commit with
    | none | some "" =>
      let within := desired.filter (·.cluster == key)
      let live := Migration.stateOfLive key owner (← (← cluster.materialize).managed) within
      if live.isEmpty then
        planned := { planned with compared := planned.compared ++ [(toString cluster, "has nothing yet")] }
        checked := checked + 1
        continue
      let comparison := Migration.compare manifest.acknowledged live within
      let reason := if commit.isNone then "has no record of the commit it runs" else "was last applied from uncommitted changes"
      planned := planned.add [(toString cluster, "from its live objects")] { comparison with notes :=
        s!"{cluster} {reason}, so deletions are checked against its live objects but changes aren't: \
           plan with --against <revision> if you know what it runs" :: comparison.notes }
      used := used ++ comparison.used
      checked := checked + 1
    | some commit => unless ← available commit do
      planned := { planned with problems := planned.problems ++
        [s!"{cluster} runs {commit.take 12}, which isn't in this repository: fetch it, or plan with --against"] }
  for commit in (targets.filterMap (·.2.2)).eraseDups do
    if commit.isEmpty || !(← available commit) then continue
    let group := targets.filter (·.2.2 == some commit)
    let clusters := group.map (·.1)
    let within (state : Migration.State) := state.filter (clusters.contains ·.cluster)
    let deployed ← IO.ofExcept (Migration.stateOf (← exportedAt repository commit owner))
    let comparison := Migration.compare manifest.acknowledged (within deployed) (within desired)
    planned := planned.add (group.map fun (_, cluster, _) => (toString cluster, s!"at {commit.take 12}")) comparison
    used := used ++ comparison.used
    checked := checked + group.length
  if checked == targets.length then
    let unused := manifest.acknowledged.filter fun id => !used.any (·.sameObject id)
    let notes := unused.map (s!"{·} is acknowledged but nothing deletes it or drops its fields: remove the acknowledgement")
    planned := { planned with notes := planned.notes ++ notes }
  return planned

def Manifest.deploy (manifest : Manifest) (owner : String) (context : Option String) (against : Option String := none) :
    IO String := do
  let some repository ← Repository.current | manifest.apply owner context
  let planned ← manifest.plan owner context against
  unless planned.notes.isEmpty && planned.problems.isEmpty && planned.replaced.isEmpty do IO.print planned.report
  unless planned.problems.isEmpty do throw <| .userError "the plan was refused; nothing was applied"
  let output ← manifest.apply owner context planned.replaced
  let commit := if repository.clean then repository.head else ""
  for (_, cluster) in manifest.targets context do cluster.record owner commit
  if repository.clean then keepDeployed commit
  else IO.println "the working tree has uncommitted changes, so the next plan can't check against this apply"
  return output

end Togepi
