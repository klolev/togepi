module

public import Togepi.Dependencies
public import Togepi.Core.Yaml
public import Togepi.Core.YamlParse
public import Togepi.Core.Object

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
  image : Option Image := none

instance : ToJson Image where
  toJson image := Json.mkObj
    [("repository", toJson image.repository), ("tag", toJson image.tag), ("digest", toJson image.digest)]

instance : ToJson Locked where
  toJson l := compactObject
    [ ("requested", toJson l.requested), ("version", toJson l.resolved.version)
    , ("appVersion", toJson l.resolved.appVersion), ("artifacts", toJson l.artifacts), ("image", toJson l.image) ]

def lockfileYaml (locked : List (String × Locked)) (source : Option String := none) : String :=
  (Json.mkObj ([("dependencies", Json.mkObj (locked.map fun (name, l) => (name, toJson l)))]
    ++ (source.map (("source", toJson ·))).toList)).toYaml

def lockSource (text : String) : Option String := do
  let [lock] ← (Yaml.parse text (plainAsText := true)).toOption | none
  (lock.getObjValAs? String "source").toOption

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

structure Response where
  status : Nat
  headers : List (String × String)
  body : String

def Response.parse (output : String) : Response :=
  let rec split (head : String) : List String → String × String
    | next :: rest => if next.startsWith "HTTP/" then split next rest else (head, "\r\n\r\n".intercalate (next :: rest))
    | [] => (head, "")
  let (head, body) := match output.splitOn "\r\n\r\n" with
    | head :: rest => split head rest
    | [] => ("", "")
  let lines := head.splitOn "\r\n"
  let status := (((lines.headD "").splitOn " ")[1]?.bind (·.toNat?)).getD 0
  let headers := lines.tail.filterMap fun line => match line.splitOn ":" with
    | name :: value => some (name.toLower, (":".intercalate value).trimAscii.toString)
    | [] => none
  ⟨status, headers, body⟩

def request (url : String) (headers : List String) (head : Bool := false) : IO Response := do
  let flags := #["-sS", "-i", "--retry", "2"] ++ (if head then #["-I"] else #[])
  Response.parse <$> run "curl" (flags ++ (headers.toArray.flatMap fun h => #["-H", h]) ++ #[url])

structure Registry where
  host : String
  name : String

def Registry.of (repository : String) : Registry :=
  match repository.splitOn "/" with
  | first :: rest@(_ :: _) =>
    if first == "docker.io" then ⟨"registry-1.docker.io", "/".intercalate (if rest.length == 1 then "library" :: rest else rest)⟩
    else if first.contains '.' || first.contains ':' || first == "localhost" then ⟨first, "/".intercalate rest⟩
    else ⟨"registry-1.docker.io", repository⟩
  | _ => ⟨"registry-1.docker.io", s!"library/{repository}"⟩

def challengeParameters (header : String) : List (String × String) :=
  ((header.drop "Bearer ".length).toString.splitOn ",").filterMap fun part => match part.splitOn "=" with
    | [key, value] => some (key.trimAscii.toString, value.trimAscii.toString.replace "\"" "")
    | _ => none

def registryToken (registry : Registry) (challenge : String) : IO String := do
  let parameters := challengeParameters challenge
  let some realm := parameters.lookup "realm" | throw <| .userError s!"{registry.host}: unsupported authentication {challenge}"
  let scope := (parameters.lookup "scope").getD s!"repository:{registry.name}:pull"
  let query := "&".intercalate (((parameters.lookup "service").map (s!"service={·}")).toList ++ [s!"scope={scope}"])
  let response ← IO.ofExcept <| Json.parse (← fetchText s!"{realm}?{query}")
  let some token := (response.getObjValAs? String "token").toOption <|> (response.getObjValAs? String "access_token").toOption
    | throw <| .userError s!"{registry.host}: no token in the authentication response"
  return token

def registryRequest (registry : Registry) (path : String) (headers : List String) (token : Option String)
    (head : Bool := false) : IO (Response × Option String) := do
  let url := s!"https://{registry.host}{path}"
  let authorized (token : Option String) := headers ++ (token.map (s!"Authorization: Bearer {·}")).toList
  let response ← request url (authorized token) head
  unless response.status == 401 do return (response, token)
  let some challenge := response.headers.lookup "www-authenticate" | return (response, token)
  let token ← registryToken registry challenge
  return (← request url (authorized (some token)) head, some token)

def nextPage (headers : List (String × String)) : Option String := do
  let link ← headers.lookup "link"
  guard ((link.splitOn "rel=\"next\"").length > 1)
  let start ← (link.splitOn "<")[1]?
  (start.splitOn ">").head?

def imageTags (repository : String) : IO (List String) := do
  let registry := Registry.of repository
  let rec pages : Nat → String → Option String → List String → IO (List String)
    | 0, _, _, tags => return tags
    | fuel + 1, path, token, tags => do
      let (response, token) ← registryRequest registry path [] token
      unless response.status == 200 do
        throw <| .userError s!"{repository}: listing tags returned HTTP {response.status}"
      let json ← IO.ofExcept (Json.parse response.body)
      let tags := tags ++ ((json.getObjValAs? (List String) "tags").toOption.getD [])
      match nextPage response.headers with
      | some next => pages fuel next token tags
      | none => return tags
  pages 1000 s!"/v2/{registry.name}/tags/list?n=1000" none []

def manifestTypes : List String :=
  [ "application/vnd.oci.image.index.v1+json", "application/vnd.docker.distribution.manifest.list.v2+json"
  , "application/vnd.oci.image.manifest.v1+json", "application/vnd.docker.distribution.manifest.v2+json" ]

def imageDigest (repository tag : String) : IO String := do
  let registry := Registry.of repository
  let (response, _) ← registryRequest registry s!"/v2/{registry.name}/manifests/{tag}"
    [s!"Accept: {", ".intercalate manifestTypes}"] none (head := true)
  let some digest := response.headers.lookup "docker-content-digest"
    | throw <| .userError s!"{repository}:{tag}: the registry returned HTTP {response.status} without a digest"
  return digest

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

def branchCommit (advertisement branch : String) : Option String :=
  let ref := s!" refs/heads/{branch}"
  (advertisement.splitOn "\n").findSome? fun line =>
    let line := (line.splitOn "\x00").headD ""
    if line.endsWith ref then some ((line.dropEnd ref.length).takeEnd 40).toString else none

def gitCommit (repository branch : String) : IO String := do
  let some commit := branchCommit (← fetchText s!"{repository}/info/refs?service=git-upload-pack") branch
    | throw <| .userError s!"{repository} has no branch {branch}"
  return commit

def resolveOne (cache : System.FilePath) (name : String) (d : Dependency) : ResolveM Locked := do
  if let (.git repository, .constraint branch) := (d.source, d.version) then
    let commit ← gitCommit repository branch
    return { requested := branch, resolved := ⟨commit, commit⟩, artifacts := [] }
  let (requested, requirement) ← requirementOf name d
  match d.source with
  | .helm repository chart =>
    let versions ← IO.ofExcept (chartVersions repository chart (← helmIndex repository))
    let version ← choose name requested requirement (versions.map (·.version))
    let some chosen := versions.find? (·.version == version) | throw <| .userError s!"{name}: {version} vanished"
    let artifact ← download chosen.url cache
    if let some digest := chosen.digest then
      unless digest == artifact.sha256 do
        throw <| .userError s!"{name}: {chosen.url} has sha256 {artifact.sha256}, but the index says {digest}"
    return { requested, resolved := ⟨chosen.version, chosen.appVersion⟩, artifacts := [artifact] }
  | .github repository asset =>
    let tag ← choose name requested requirement (← releaseTags repository)
    let artifacts ← asset.toList.mapM fun asset => download s!"https://github.com/{repository}/releases/download/{tag}/{asset}" cache
    return { requested, resolved := ⟨tag, tag⟩, artifacts }
  | .git _ => throw <| .userError s!"{name}: a git dependency's version is the branch it follows"
  | .image repository variant =>
    let suffix := (variant.map (s!"-{·}")).getD ""
    let versions := (← imageTags repository).filterMap fun tag =>
      if suffix.isEmpty then some tag else (tag.dropSuffix? suffix).map (·.toString)
    let version ← choose name requested requirement versions
    let tag := version ++ suffix
    return { requested, resolved := ⟨version, version⟩, artifacts := [], image := some ⟨repository, tag, ← imageDigest repository tag⟩ }
  | .url locations =>
    let version ← match requirement with
      | .exact version => pure version
      | .range _ => throw <| .userError s!"{name}: url dependencies need an exact version"
    let resolved : Resolved := ⟨version, version⟩
    return { requested, resolved, artifacts := ← (locations resolved).mapM (download · cache) }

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
