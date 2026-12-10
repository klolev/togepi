module

public import Togepi.Resolve
public import Togepi.Codegen

@[expose] public section

open Lean (Json)

namespace Togepi

structure LockEntry where
  version : String
  artifacts : List Artifact
  image : Option Image

def readLock (path : System.FilePath) : IO (List (String × LockEntry)) := do
  let [lock] ← IO.ofExcept (Yaml.parse (← IO.FS.readFile path) (plainAsText := true))
    | throw <| .userError s!"{path} is not a single YAML document"
  let .ok (.obj dependencies) := lock.getObjVal? "dependencies" | return []
  return dependencies.toList.map fun (name, entry) =>
    let text (json : Json) (field : String) := (json.getObjValAs? String field).toOption
    let artifacts := match entry.getObjVal? "artifacts" with
      | .ok (.arr artifacts) => artifacts.toList.filterMap fun a => return ⟨← text a "url", ← text a "sha256"⟩
      | _ => []
    let image := (entry.getObjVal? "image").toOption.bind fun image =>
      return ⟨← text image "repository", ← text image "tag", ← text image "digest"⟩
    (name, ⟨(text entry "version").getD "", artifacts, image⟩)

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

def generate (dependencies : Dependencies) (lock : List (String × LockEntry)) (cache output : System.FilePath) :
    IO (List String) := do
  if ← output.pathExists then IO.FS.removeDirAll output
  IO.FS.createDirAll output
  let mut modules := #[]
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
    let artifacts := locked.artifacts
    let directory := output / Codegen.pascal name
    let paths ← artifacts.mapM (cachedArtifact cache)
    let lookup := match d.source, paths with
      | .helm _ _ release, [path] => if release.lookup then some (path.toString, release.name.getD name, release.values) else none
      | _, _ => none
    let (texts, chart) ← match d.source with
      | .helm _ _ release => do
        pure (← paths.mapM (renderChart (release.name.getD name) release.values · (cache / "values.json")), true)
      | _ => do pure (← paths.mapM IO.FS.readFile, false)
    let text := "\n---\n".intercalate texts
    let objects ← IO.ofExcept (Yaml.parse text)
    let objects := if chart then placeInRelease objects else objects
    let mut report : Codegen.CelReport := {}
    for crd in objects.filter isCrd do
      let (kind, source, crdReport) ← IO.ofExcept ((Codegen.crdModule moduleName crd).mapError (s!"{name}: {·}"))
      report := { checked := report.checked + crdReport.checked, transitions := report.transitions + crdReport.transitions
                  skipped := report.skipped ++ crdReport.skipped }
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / s!"{kind}.lean") source
      modules := modules.push s!"{moduleName}.{kind}"
    if report.checked + report.transitions + report.skipped.length > 0 then
      IO.println s!"{name}: {report.checked} CEL rules checked at compile time, {report.transitions} need the live object, {report.skipped.length} not checked"
      for skipped in report.skipped do IO.println s!"  {skipped}"
    if chart then
      let source ← IO.ofExcept ((Codegen.releaseModule moduleName objects lookup locked.version).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") source
      modules := modules.push moduleName
    else
      let source ← IO.ofExcept ((Codegen.bundleModule moduleName text objects d.substituteVars locked.version).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") source
      modules := modules.push moduleName
  IO.FS.writeFile (output.withExtension "lean") (String.join (modules.toList.map (s!"import {·}\n")))
  return modules.toList

end Togepi
