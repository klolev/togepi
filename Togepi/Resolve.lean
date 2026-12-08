module

public import Togepi.Dependencies
public import Togepi.Core.Yaml
public import Togepi.Core.YamlParse

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure Artifact where
  url : String
  sha256 : String

instance : ToJson Artifact := ⟨fun a => Json.mkObj [("url", toJson a.url), ("sha256", toJson a.sha256)]⟩

structure Locked where
  requested : String
  resolved : Resolved
  artifacts : List Artifact

instance : ToJson Locked where
  toJson l := Json.mkObj
    [ ("requested", toJson l.requested), ("version", toJson l.resolved.version)
    , ("appVersion", toJson l.resolved.appVersion), ("artifacts", toJson l.artifacts) ]

def lockfileYaml (locked : List (String × Locked)) : String :=
  (Json.mkObj [("dependencies", Json.mkObj (locked.map fun (name, l) => (name, toJson l)))]).toYaml

def run (command : String) (args : Array String) : IO String := do
  let output ← IO.Process.output { cmd := command, args }
  unless output.exitCode == 0 do
    throw <| .userError s!"{command} {" ".intercalate args.toList} failed: {output.stderr}"
  return output.stdout

def fetchText (url : String) (headers : List String := []) : IO String :=
  run "curl" (#["-fsSL", "--retry", "2"] ++ (headers.toArray.flatMap fun h => #["-H", h]) ++ #[url])

def sha256File (path : System.FilePath) : IO String := do
  let output ← try run "sha256sum" #[path.toString] catch _ => run "shasum" #["-a", "256", path.toString]
  return (output.splitOn " ").headD ""

def download (url : String) (cache : System.FilePath) : IO Artifact := do
  IO.FS.createDirAll cache
  let incomplete := cache / "download.partial"
  discard <| run "curl" #["-fsSL", "--retry", "2", "-o", incomplete.toString, url]
  let sha256 ← sha256File incomplete
  IO.FS.rename incomplete (cache / sha256)
  return ⟨url, sha256⟩

structure ChartVersion where
  version : String
  appVersion : String
  url : String
  digest : Option String

def absoluteUrl (repository url : String) : String :=
  if url.startsWith "https://" || url.startsWith "http://" then url
  else (if repository.endsWith "/" then repository else repository ++ "/") ++ url

def chartVersions (repository chart : String) (index : Json) : Except String (List ChartVersion) := do
  let some (.arr entries) := (index.getObjVal? "entries" |>.toOption).bind (·.getObjVal? chart |>.toOption)
    | throw s!"chart {chart} not found in {repository}"
  entries.toList.filterMapM fun entry => do
    let some version := (entry.getObjValAs? String "version").toOption | return none
    let appVersion := ((entry.getObjValAs? String "appVersion").toOption).getD version
    let some url := ((entry.getObjValAs? (List String) "urls").toOption).bind (·.head?) | return none
    return some ⟨version, appVersion, absoluteUrl repository url, (entry.getObjValAs? String "digest").toOption⟩

def githubTags (repository : String) : IO (List String) := do
  let token ← IO.getEnv "GITHUB_TOKEN"
  let headers := ["Accept: application/vnd.github+json"] ++ (token.map (s!"Authorization: Bearer {·}")).toList
  let releases ← IO.ofExcept <| Json.parse (← fetchText s!"https://api.github.com/repos/{repository}/releases?per_page=100" headers)
  let .arr releases := releases | throw <| .userError s!"unexpected GitHub response for {repository}"
  return releases.toList.filterMap fun release => (release.getObjValAs? String "tag_name").toOption

structure Resolver where
  indexes : List (String × Json) := []
  tags : List (String × List String) := []
  locked : List (String × Locked) := []

abbrev ResolveM := StateT Resolver IO

def helmIndex (repository : String) : ResolveM Json := do
  if let some index := (← get).indexes.lookup repository then return index
  let text ← fetchText (absoluteUrl repository "index.yaml")
  let [index] ← IO.ofExcept (Yaml.parse text (plainAsText := true)) | throw <| .userError s!"bad index.yaml in {repository}"
  modify fun r => { r with indexes := (repository, index) :: r.indexes }
  return index

def releaseTags (repository : String) : ResolveM (List String) := do
  if let some tags := (← get).tags.lookup repository then return tags
  let tags ← githubTags repository
  modify fun r => { r with tags := (repository, tags) :: r.tags }
  return tags

def requirementOf (name : String) (d : Dependency) : ResolveM (String × Requirement) := do
  match d.version with
  | .constraint text =>
    let some requirement := Requirement.parse? text | throw <| .userError s!"{name}: invalid version {text}"
    return (text, requirement)
  | .follows target pick =>
    let some followed := (← get).locked.lookup target | throw <| .userError s!"{name}: {target} is not resolved"
    return (s!"follows {target}", .exact (pick followed.resolved))

def choose (name : String) (requested : String) (requirement : Requirement) (available : List String) : IO String := do
  let some version := requirement.best available
    | throw <| .userError s!"{name}: no version matches {requested}"
  return version

def resolveOne (cache : System.FilePath) (name : String) (d : Dependency) : ResolveM Locked := do
  let (requested, requirement) ← requirementOf name d
  match d.source with
  | .helm repository chart _ =>
    let versions ← IO.ofExcept (chartVersions repository chart (← helmIndex repository))
    let version ← choose name requested requirement (versions.map (·.version))
    let some chosen := versions.find? (·.version == version) | throw <| .userError s!"{name}: {version} vanished"
    let artifact ← download chosen.url cache
    if let some digest := chosen.digest then
      unless digest == artifact.sha256 do
        throw <| .userError s!"{name}: {chosen.url} has sha256 {artifact.sha256}, but the index says {digest}"
    return ⟨requested, ⟨chosen.version, chosen.appVersion⟩, [artifact]⟩
  | .github repository asset =>
    let tag ← choose name requested requirement (← releaseTags repository)
    let artifact ← download s!"https://github.com/{repository}/releases/download/{tag}/{asset}" cache
    return ⟨requested, ⟨tag, tag⟩, [artifact]⟩
  | .url locations =>
    let version ← match requirement with
      | .exact version => pure version
      | .range _ => throw <| .userError s!"{name}: url dependencies need an exact version"
    let resolved : Resolved := ⟨version, version⟩
    return ⟨requested, resolved, ← (locations resolved).mapM (download · cache)⟩

def resolveAll (dependencies : Dependencies) (cache : System.FilePath) : IO (List (String × Locked)) := do
  let rec loop : Nat → List (String × Dependency) → ResolveM Unit
    | _, [] => pure ()
    | 0, _ => throw <| .userError "dependency versions follow each other in a cycle"
    | fuel + 1, pending => do
      let resolved := (← get).locked.map (·.1)
      let (ready, waiting) := pending.partition fun (_, d) => d.followed?.all resolved.contains
      for (name, d) in ready do
        let locked ← resolveOne cache name d
        modify fun r => { r with locked := r.locked ++ [(name, locked)] }
      loop fuel waiting
  let ((), resolver) ← (loop (dependencies.entries.entries.length + 1) dependencies.entries.entries).run {}
  return dependencies.entries.keys.filterMap fun name => (resolver.locked.lookup name).map (name, ·)

end Togepi
