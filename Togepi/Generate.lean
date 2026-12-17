module

public import Togepi.Resolve
public import Togepi.Values
public import Togepi.Schema
public import Togepi.History

@[expose] public section

open Lean (Json)

namespace Togepi

structure LockEntry where
  version : String
  artifacts : List Artifact
  image : Option Image

def parseLock (text : String) (source : String) : IO (List (String × LockEntry)) := do
  let [lock] ← IO.ofExcept (Yaml.parse text (plainAsText := true))
    | throw <| .userError s!"{source} is not a single YAML document"
  let .ok (.obj dependencies) := lock.getObjVal? "dependencies" | return []
  return dependencies.toList.map fun (name, entry) =>
    let text (json : Json) (field : String) := (json.getObjValAs? String field).toOption
    let artifacts := match entry.getObjVal? "artifacts" with
      | .ok (.arr artifacts) => artifacts.toList.filterMap fun a => return ⟨← text a "url", ← text a "sha256"⟩
      | _ => []
    let image := (entry.getObjVal? "image").toOption.bind fun image =>
      return ⟨← text image "repository", ← text image "tag", ← text image "digest"⟩
    (name, ⟨(text entry "version").getD "", artifacts, image⟩)

def readLock (path : System.FilePath) : IO (List (String × LockEntry)) := do
  parseLock (← IO.FS.readFile path) path.toString

def cachedArtifact (cache : System.FilePath) (artifact : Artifact) : IO System.FilePath := do
  let path := cache / artifact.sha256
  unless ← path.pathExists do
    let downloaded ← download artifact.url cache
    unless downloaded.sha256 == artifact.sha256 do
      throw <| .userError s!"{artifact.url} now has sha256 {downloaded.sha256}, but togepi.lock says {artifact.sha256}; run togepi update"
  return path

inductive Content
  | pin
  | chart (package : Helm.Package)
  | documents (text : String) (objects : List Json)

def Content.crds : Content → List Json
  | .pin => []
  | .chart package => package.definedCrds
  | .documents _ objects => objects.filter Helm.isCrd

def contentOf (cache : System.FilePath) (name : String) (d : Dependency) (locked : LockEntry) : IO Content := do
  let paths ← locked.artifacts.mapM (cachedArtifact cache)
  if paths.isEmpty then return .pin
  let .helm .. := d.source | do
    let text := "\n---\n".intercalate (← paths.mapM IO.FS.readFile)
    return .documents text (← IO.ofExcept (Yaml.parse text))
  let [path] := paths | throw <| .userError s!"{name}: togepi.lock should have one file for a chart; run togepi update"
  let some package ← chartPackage path cache | throw <| .userError s!"{name}: {path} isn't a chart"
  return .chart package

def definitionsOf (objects : List Json) : History.Definitions :=
  (objects.filter Helm.isCrd).filterMap fun crd => do
    return (← ((crd.getObjValD "metadata").getObjValAs? String "name").toOption, crd)

def historyDirectory (version : String) : String :=
  "V" ++ (withoutV version).map fun c => if c.isAlphanum then c else '_'

def advanceHistory (dependencies : Dependencies) (previous current : List (String × LockEntry))
    (history : List (String × List History.Entry)) (cache : System.FilePath) : IO (List (String × List History.Entry)) :=
  dependencies.entries.entries.filterMapM fun (name, d) => do
    let entries := (history.lookup name).getD []
    let some now := current.lookup name | return none
    let some before := previous.lookup name | return some (name, entries)
    if before.version == now.version || before.artifacts.isEmpty || now.artifacts.isEmpty then return some (name, entries)
    let older := definitionsOf (← contentOf cache name d before).crds
    let newer := definitionsOf (← contentOf cache name d now).crds
    return some (name, ← IO.ofExcept ((History.advance before.version older entries now.version newer).mapError
      (IO.userError s!"{name}: can't rebuild its history: {·}")))

def pruneHistory (dependencies : Dependencies) (lock : List (String × LockEntry)) (used : List (String × String))
    (history : List (String × List History.Entry)) (cache : System.FilePath) :
    IO (List (String × List History.Entry) × List (String × String)) := do
  let mut kept := []
  let mut removed := []
  for (name, entries) in history do
    let keep := entries.filter fun entry => used.contains (name, entry.version)
    removed := removed ++ (entries.filter fun entry => !used.contains (name, entry.version)).map (name, ·.version)
    if keep.length == entries.length then kept := kept ++ [(name, entries)]; continue
    let some d := dependencies.entries.entries.lookup name | continue
    let some locked := lock.lookup name | continue
    let current := definitionsOf (← contentOf cache name d locked).crds
    kept := kept ++ [(name, ← IO.ofExcept ((History.keep current entries (keep.map (·.version))).mapError
      (IO.userError s!"{name}: can't rebuild its history: {·}")))]
  return (kept, removed)

def generate (dependencies : Dependencies) (lock : List (String × LockEntry)) (cache output : System.FilePath)
    (history : List (String × List History.Entry) := []) : IO (List String) := do
  if ← output.pathExists then IO.FS.removeDirAll output
  IO.FS.createDirAll output
  let contents ← dependencies.entries.entries.mapM fun (name, d) => do
    let some locked := lock.lookup name | throw <| .userError s!"{name} is not in togepi.lock; run togepi update"
    return (name, d, locked, ← contentOf cache name d locked)
  let mut modules := #[]
  let mut used : List String := []
  let mut kinds : List (String × List String) := []
  let schemas := Schemas.load (Schemas.definitionsSource (contents.flatMap (·.2.2.2.crds)))
  if contents.any fun (_, _, _, content) => content matches .chart .. then
    if contents.any (Codegen.pascal ·.1 == "Schemas") then throw <| .userError "a dependency can't be named schemas next to a chart"
    let definitions := Schemas.definitionsSource (contents.flatMap (·.2.2.2.crds))
    IO.FS.writeFile (output / "Schemas.json") definitions
    modules := modules.push "Vendor.Schemas"
  for (name, d, locked, content) in contents do
    let moduleName := s!"Vendor.{Codegen.pascal name}"
    if let .image repository := d.source then
      unless locked.image.any (·.repository == repository) do
        throw <| .userError s!"{name}: togepi.lock has no image for {repository}; run togepi update"
    if content matches .pin then
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") (Codegen.pinModule moduleName locked.version locked.image)
      modules := modules.push moduleName
      continue
    let directory := output / Codegen.pascal name
    let mut report : Codegen.CelReport := {}
    let mut current : List (String × String × List (String × String)) := []
    for crd in content.crds do
      let generated ← IO.ofExcept ((Codegen.crdModule moduleName crd (versionName := some locked.version)).mapError
        (s!"{name}: {·}"))
      report := { checked := report.checked + generated.report.checked
                  transitions := report.transitions + generated.report.transitions
                  skipped := report.skipped ++ generated.report.skipped }
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / s!"{generated.kind}.lean") generated.source
      modules := modules.push s!"{moduleName}.{generated.kind}"
      kinds := kinds ++ [(s!"{moduleName}.{generated.kind}", generated.customKinds)]
      if let some (definition, _) := (definitionsOf [crd]).head? then
        current := (definition, s!"{moduleName}.{generated.kind}", generated.known) :: current
    let retained ← IO.ofExcept ((History.versions (definitionsOf content.crds) ((history.lookup name).getD [])).mapError
      (IO.userError s!"{name}: can't rebuild its history: {·}"))
    for (version, definitions) in retained do
      let folder := historyDirectory version
      for (definition, crd) in definitions do
        let (imports, shared) := match current.lookup definition with
          | some (module, known) => ([module], known)
          | none => ([], [])
        let generated ← IO.ofExcept ((Codegen.crdModule s!"{moduleName}.«{version}»" crd (shared := some shared)
          (imports := imports)).mapError (s!"{name} {version}: {·}"))
        IO.FS.createDirAll (directory / "History" / folder)
        IO.FS.writeFile (directory / "History" / folder / s!"{generated.kind}.lean") generated.source
        modules := modules.push s!"{moduleName}.History.{folder}.{generated.kind}"
    if report.checked + report.transitions + report.skipped.length > 0 then
      IO.println s!"{name}: {report.checked} CEL rules checked at compile time, {report.transitions} checked against the deployed object, {report.skipped.length} not checked"
      for skipped in report.skipped do IO.println s!"  {skipped}"
    match content with
    | .pin => pure ()
    | .chart package => do
      let data := package.toJson.compress
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / "chart.json") data
      let values ← IO.ofExcept ((Codegen.valuesModule moduleName package schemas).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (directory / "Values.lean") values.source
      used := used ++ values.definitions
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") (Codegen.releaseModule moduleName name locked.version
        s!"{Codegen.pascal name}/chart.json" (hash data) (package.calls "lookup"))
      modules := modules.push moduleName |>.push s!"{moduleName}.Values"
    | .documents text objects => do
      let source ← IO.ofExcept ((Codegen.bundleModule moduleName text objects d.substituteVars locked.version).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") source
      modules := modules.push moduleName
  if contents.any fun (_, _, _, content) => content matches .chart .. then
    IO.FS.writeFile (output / "Schemas.lean") (Codegen.schemasModule (hash (← IO.FS.readFile (output / "Schemas.json")))
      (kinds.map (·.1)) (kinds.flatMap (·.2)))
    IO.FS.createDirAll (output / "Schemas")
    IO.FS.writeFile (output / "Schemas" / "Kubernetes.lean") (schemas.typesModule used.eraseDups)
    modules := modules.push "Vendor.Schemas.Kubernetes"
  IO.FS.writeFile (output.withExtension "lean") (String.join (modules.toList.map (s!"import {·}\n")))
  return modules.toList

end Togepi
