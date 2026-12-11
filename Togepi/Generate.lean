module

public import Togepi.Resolve
public import Togepi.Codegen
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

def renderChart (release : String) (values : Json) (archive valuesFile : System.FilePath) : IO String := do
  IO.FS.writeFile valuesFile (if values == .null then "{}" else values.compress)
  run "helm" #["template", release, archive.toString, "--namespace", Codegen.releaseNamespace,
    "--include-crds", "--skip-tests", "--values", valuesFile.toString]

def isCrd (object : Json) : Bool := (object.getObjValAs? String "kind").toOption == some "CustomResourceDefinition"

def kindOf (object : Json) : String := (object.getObjValAs? String "kind").toOption.getD ""

def clusterScopedKinds : List String :=
  [ "Namespace", "Node", "PersistentVolume", "ClusterRole", "ClusterRoleBinding", "CustomResourceDefinition"
  , "StorageClass", "CSIDriver", "CSINode", "VolumeAttachment", "PriorityClass", "RuntimeClass", "IngressClass"
  , "MutatingWebhookConfiguration", "ValidatingWebhookConfiguration", "ValidatingAdmissionPolicy"
  , "ValidatingAdmissionPolicyBinding", "APIService", "CertificateSigningRequest", "FlowSchema"
  , "PriorityLevelConfiguration" ]

def placeInRelease (objects : List Json) : List Json :=
  let clusterKinds := clusterScopedKinds ++ (objects.filter isCrd).filterMap fun crd => do
    let spec ← (crd.getObjVal? "spec").toOption
    guard ((spec.getObjValAs? String "scope").toOption == some "Cluster")
    (spec.getObjVal? "names" >>= (·.getObjValAs? String "kind")).toOption
  objects.filterMap fun object =>
    if kindOf object == "" then none else
    let metadata := (object.getObjVal? "metadata").toOption.getD (Json.mkObj [])
    if clusterKinds.contains (kindOf object) || (metadata.getObjVal? "namespace").isOk then some object
    else some (object.setObjVal! "metadata" (metadata.setObjVal! "namespace" Codegen.releaseNamespace))

structure Rendered where
  text : String
  objects : List Json
  chart : Bool
  lookup : Option (String × String × Json)

def render (cache : System.FilePath) (name : String) (d : Dependency) (locked : LockEntry) : IO Rendered := do
  let paths ← locked.artifacts.mapM (cachedArtifact cache)
  let lookup := match d.source, paths with
    | .helm _ _ release, [path] => if release.lookup then some (path.toString, release.name.getD name, release.values) else none
    | _, _ => none
  let (texts, chart) ← match d.source with
    | .helm _ _ release => do
      pure (← paths.mapM (renderChart (release.name.getD name) release.values · (cache / "values.json")), true)
    | _ => do pure (← paths.mapM IO.FS.readFile, false)
  let text := "\n---\n".intercalate texts
  let objects ← IO.ofExcept (Yaml.parse text)
  return ⟨text, if chart then placeInRelease objects else objects, chart, lookup⟩

def definitionsOf (objects : List Json) : History.Definitions :=
  (objects.filter isCrd).filterMap fun crd => do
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
    let older := definitionsOf (← render cache name d before).objects
    let newer := definitionsOf (← render cache name d now).objects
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
    let current := definitionsOf (← render cache name d locked).objects
    kept := kept ++ [(name, ← IO.ofExcept ((History.keep current entries (keep.map (·.version))).mapError
      (IO.userError s!"{name}: can't rebuild its history: {·}")))]
  return (kept, removed)

def generate (dependencies : Dependencies) (lock : List (String × LockEntry)) (cache output : System.FilePath)
    (history : List (String × List History.Entry) := []) : IO (List String) := do
  if ← output.pathExists then IO.FS.removeDirAll output
  IO.FS.createDirAll output
  let mut modules := #[]
  let mut histories : List String := []
  for (name, d) in dependencies.entries.entries do
    let some locked := lock.lookup name | throw <| .userError s!"{name} is not in togepi.lock; run togepi update"
    let moduleName := s!"Vendor.{Codegen.pascal name}"
    if let .image repository := d.source then
      unless locked.image.any (·.repository == repository) do
        throw <| .userError s!"{name}: togepi.lock has no image for {repository}; run togepi update"
    if locked.artifacts.isEmpty then
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") (Codegen.pinModule moduleName locked.version locked.image)
      modules := modules.push moduleName
      continue
    let directory := output / Codegen.pascal name
    let ⟨text, objects, chart, lookup⟩ ← render cache name d locked
    let mut report : Codegen.CelReport := {}
    let mut current : List (String × String × List (String × String)) := []
    for crd in objects.filter isCrd do
      let generated ← IO.ofExcept ((Codegen.crdModule moduleName crd (versionName := some locked.version)).mapError
        (s!"{name}: {·}"))
      report := { checked := report.checked + generated.report.checked
                  transitions := report.transitions + generated.report.transitions
                  skipped := report.skipped ++ generated.report.skipped }
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / s!"{generated.kind}.lean") generated.source
      modules := modules.push s!"{moduleName}.{generated.kind}"
      if let some (definition, _) := (definitionsOf [crd]).head? then
        current := (definition, s!"{moduleName}.{generated.kind}", generated.known) :: current
    let retained ← IO.ofExcept ((History.versions (definitionsOf objects) ((history.lookup name).getD [])).mapError
      (IO.userError s!"{name}: can't rebuild its history: {·}"))
    let mut retainedTypes := []
    let mut historyModules := []
    for (version, definitions) in retained do
      let folder := historyDirectory version
      for (definition, crd) in definitions do
        let spec := crd.getObjValD "spec"
        let group := (spec.getObjValAs? String "group").toOption.getD ""
        let kind := ((spec.getObjValD "names").getObjValAs? String "kind").toOption.getD ""
        if let .arr versions := spec.getObjValD "versions" then
          for served in versions.toList do
            if served.getObjValD "served" == false then continue
            let some api := (served.getObjValAs? String "name").toOption | continue
            retainedTypes := retainedTypes ++
              [(⟨group, api, kind⟩, version, s!"{moduleName}.«{version}».{Codegen.pascal api}.{kind}")]
        let (imports, shared) := match current.lookup definition with
          | some (module, known) => ([module], known)
          | none => ([], [])
        let generated ← IO.ofExcept ((Codegen.crdModule s!"{moduleName}.«{version}»" crd (shared := some shared)
          (imports := imports)).mapError (s!"{name} {version}: {·}"))
        IO.FS.createDirAll (directory / "History" / folder)
        IO.FS.writeFile (directory / "History" / folder / s!"{generated.kind}.lean") generated.source
        modules := modules.push s!"{moduleName}.History.{folder}.{generated.kind}"
        historyModules := historyModules ++ [s!"{moduleName}.History.{folder}.{generated.kind}"]
    unless retainedTypes.isEmpty do
      IO.FS.writeFile (directory / "History.lean") (Codegen.retainedModule s!"{moduleName}.History" historyModules retainedTypes)
      modules := modules.push s!"{moduleName}.History"
      histories := histories ++ [s!"{moduleName}.History.retained"]
    if report.checked + report.transitions + report.skipped.length > 0 then
      IO.println s!"{name}: {report.checked} CEL rules checked at compile time, {report.transitions} checked against the deployed object, {report.skipped.length} not checked"
      for skipped in report.skipped do IO.println s!"  {skipped}"
    if chart then
      let source ← IO.ofExcept ((Codegen.releaseModule moduleName objects lookup locked.version).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") source
      modules := modules.push moduleName
    else
      let source ← IO.ofExcept ((Codegen.bundleModule moduleName text objects d.substituteVars locked.version).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") source
      modules := modules.push moduleName
  let retained := if histories.isEmpty then "[]" else " ++ ".intercalate histories
  IO.FS.writeFile (output.withExtension "lean") (String.join (("Togepi" :: modules.toList).map (s!"import {·}\n"))
    ++ s!"\ndef Vendor.retained : List Togepi.Retained := {retained}\n")
  return modules.toList

end Togepi
