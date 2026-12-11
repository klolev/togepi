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

def prepare (retained : List Retained) (acknowledged : List ObjectId) (deployed desired : State) : Prepared :=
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
        else
        let normalized : Except String (Json × List String) := match previous.origin, entry.origin with
          | some deployedVersion, some current =>
            if deployedVersion == current then pure (body previous.json, []) else
            match retained.find? fun r => r.gvk == previous.id.gvk && r.version == deployedVersion with
            | some types => do pure (← types.normalize (body previous.json), [])
            | none => pure (body previous.json,
                [s!"{entry.id} was deployed with {deployedVersion}, whose types aren't kept, so it's read with the current types"])
          | _, _ => pure (body previous.json, [])
        match normalized with
        | .error message => keep previous [] [s!"{entry.id} doesn't fit the types it was deployed with: {message}"]
        | .ok (normalized, notes) => match prune normalized with
          | .error message => keep previous notes [s!"{entry.id} as deployed doesn't fit the current types: {message}"]
          | .ok pruned =>
            let lost := ((History.diff normalized pruned).filter (·.getObjValD "op" == Json.str "remove")).filterMap
              fun operation => (operation.getObjValAs? String "path").toOption.map fieldPath
            let read := { previous with json := withBody previous.json pruned }
            if lost.isEmpty then keep read notes
            else if acknowledged.any (·.sameObject entry.id) then keep read notes [] [entry.id]
            else keep read notes [s!"{entry.id}: {", ".intercalate lost} {if lost.length == 1 then "is" else "are"} set as deployed \
              but the current types have no place for {if lost.length == 1 then "it" else "them"}, so applying drops \
              {if lost.length == 1 then "it" else "them"}"]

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

def deployedRef (owner : String) : String := s!"refs/togepi/deployed/{owner}"

def recordName (owner : String) : String := s!"togepi-deployed-{owner.toLower.map fun c => if c == '_' then '-' else c}"

def Kubeconfig.recordedCommit (cluster : Kubeconfig) (owner : String) : IO (Option String) := do
  let output ← (← cluster.materialize).kubectl #["get", "configmap", recordName owner, "--namespace", "kube-system",
    "--output", "jsonpath={.data.commit}"]
  return if output.exitCode == 0 && !output.stdout.trimAscii.isEmpty then some output.stdout.trimAscii.toString else none

def Kubeconfig.record (cluster : Kubeconfig) (owner : String) (commit : Option String) : IO Unit := do
  let record := Json.mkObj
    [ ("apiVersion", "v1"), ("kind", "ConfigMap")
    , ("metadata", Json.mkObj [("name", toJson (recordName owner)), ("namespace", "kube-system")])
    , ("data", Json.mkObj [("manifest", toJson owner), ("commit", toJson (commit.getD ""))]) ]
  discard <| (← cluster.materialize).run ("apply" :: serverSideArgs).toArray (Json.toYamlDocuments [record])

def remote : IO (Option String) := do
  if let some upstream ← gitOutput #["rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{upstream}"] then
    if let some name := (upstream.splitOn "/").head? then return some name
  match ((← gitOutput #["remote"]).getD "").splitOn "\n" |>.filter (!·.isEmpty) with
  | [only] => return some only
  | _ => return none

def fetchDeployed : IO Unit := do
  let some remote ← remote | return
  discard <| gitOutput #["fetch", "--quiet", remote, "+refs/togepi/*:refs/togepi/*"]

def publishDeployed (owner : String) (commit : Option String) : IO Unit := do
  let some remote ← remote | return
  let ref := deployedRef owner
  let refspec := match commit with
    | some _ => s!"+{ref}:{ref}"
    | none => s!":{ref}"
  if (← gitOutput #["push", "--quiet", remote, refspec]).isNone then
    IO.eprintln s!"togepi: warning: couldn't push {ref} to {remote}; other clones won't see this deploy"

def deployedCommit (owner : String) (clusters : List Kubeconfig) : IO (Option String) := do
  fetchDeployed
  if let some commit ← gitOutput #["rev-parse", "--verify", "--quiet", deployedRef owner] then return some commit
  for cluster in clusters do
    if let some commit ← cluster.recordedCommit owner then return some commit
  return none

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
  commit : String
  steps : List String
  replaced : List Migration.Key
  notes : List String
  problems : List String

def changedClaims (deployed manifest : Migration.State) (key : Migration.Key) : Bool :=
  key.2.gvk.kind == "StatefulSet" && key.2.gvk.group == "apps" &&
    let templates (state : Migration.State) := (state.lookup key).map fun entry =>
      (entry.json.getObjValD "spec").getObjValD "volumeClaimTemplates"
    templates deployed != templates manifest

def Manifest.planAgainst (manifest : Manifest) (commit owner : String) (repository : Repository)
    (retained : List Retained) : IO Planned := do
  let deployed ← IO.ofExcept (Migration.stateOf (← exportedAt repository commit owner))
  let desired := Migration.stateOfObjects manifest.ordered
  let prepared := Migration.prepare retained manifest.acknowledged deployed desired
  let deployed := prepared.deployed
  match Migration.generate { acknowledged := manifest.acknowledged } deployed desired with
  | .error problems => return ⟨commit, [], [], prepared.notes, prepared.problems ++ problems⟩
  | .ok plan =>
    let removed := plan.removed.flatMap fun key => (deployed.cascade key).map (·.id)
    let unused := manifest.acknowledged.filter fun id => !(removed ++ prepared.dropped).any (·.sameObject id)
    let claims := (plan.replaced.filter (changedClaims deployed desired)).map fun key =>
      s!"{key.2} keeps its existing claims, which don't pick up the new volumeClaimTemplates: resize them separately"
    return ⟨commit, plan.describe, plan.replaced, prepared.notes ++ claims
      ++ unused.map (s!"{·} is acknowledged but nothing deletes it: remove the acknowledgement"), prepared.problems⟩

def Planned.report (planned : Planned) : String :=
  s!"compared with {planned.commit.take 12}, as deployed\n" ++ String.join (planned.steps.map (s!"{·}\n"))
    ++ String.join (planned.notes.map (s!"note: {·}\n")) ++ String.join (planned.problems.map (s!"refused: {·}\n"))

def Manifest.clusters (manifest : Manifest) (context : Option String) : List Kubeconfig :=
  match (Bundle.clusters manifest.bundle.objects).filterMap id with
  | [] => [{ context }]
  | clusters => clusters

def Manifest.plan (manifest : Manifest) (owner : String) (context : Option String) (against : Option String)
    (retained : List Retained := []) : IO (Option Planned) := do
  let some repository ← Repository.current
    | throw <| .userError "this project isn't committed to git, so there is no deployed commit to compare with"
  let commit ← match against with
    | some revision => some <$> git #["rev-parse", "--verify", revision]
    | none => deployedCommit owner (manifest.clusters context)
  let some commit := commit | return none
  some <$> manifest.planAgainst commit owner repository retained

def Manifest.deploy (manifest : Manifest) (owner : String) (context : Option String) (retained : List Retained := []) :
    IO String := do
  let some repository ← Repository.current | manifest.apply owner context
  let planned ← manifest.plan owner context none retained
  match planned with
  | none => IO.println "no deployed commit is recorded, so immutable fields aren't checked before applying"
  | some planned =>
    unless planned.notes.isEmpty && planned.problems.isEmpty && planned.replaced.isEmpty do IO.print planned.report
    unless planned.problems.isEmpty do throw <| .userError "the plan was refused; nothing was applied"
  let output ← manifest.apply owner context ((planned.map (·.replaced)).getD [])
  let commit := if repository.clean then some repository.head else none
  for cluster in manifest.clusters context do cluster.record owner commit
  match commit with
  | some commit => discard <| git #["update-ref", deployedRef owner, commit]
  | none =>
    discard <| gitOutput #["update-ref", "-d", deployedRef owner]
    IO.println "the working tree has uncommitted changes, so no deployed commit was recorded"
  publishDeployed owner commit
  return output

end Togepi
