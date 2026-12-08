module

public import Togepi.Resolve
public import Togepi.Codegen

@[expose] public section

open Lean (Json)

namespace Togepi

def readLock (path : System.FilePath) : IO (List (String × List Artifact)) := do
  let [lock] ← IO.ofExcept (Yaml.parse (← IO.FS.readFile path) (plainAsText := true))
    | throw <| .userError s!"{path} is not a single YAML document"
  let .ok (.obj dependencies) := lock.getObjVal? "dependencies" | return []
  return dependencies.toList.map fun (name, entry) =>
    let artifacts := match entry.getObjVal? "artifacts" with
      | .ok (.arr artifacts) => artifacts.toList.filterMap fun a => do
        return ⟨← (a.getObjValAs? String "url").toOption, ← (a.getObjValAs? String "sha256").toOption⟩
      | _ => []
    (name, artifacts)

def cachedArtifact (cache : System.FilePath) (artifact : Artifact) : IO System.FilePath := do
  let path := cache / artifact.sha256
  unless ← path.pathExists do
    let downloaded ← download artifact.url cache
    unless downloaded.sha256 == artifact.sha256 do
      throw <| .userError s!"{artifact.url} now has sha256 {downloaded.sha256}, but togepi.lock says {artifact.sha256}; run togepi update"
  return path

def chartCrds (archive : System.FilePath) (scratch : System.FilePath) : IO (List String) := do
  if ← scratch.pathExists then IO.FS.removeDirAll scratch
  IO.FS.createDirAll scratch
  discard <| run "tar" #["-xzf", archive.toString, "-C", scratch.toString]
  let files ← scratch.walkDir
  let crds := files.filter fun f =>
    (f.components.contains "crds") && (f.extension == some "yaml" || f.extension == some "yml")
  crds.toList.mapM IO.FS.readFile

def isCrd (object : Json) : Bool := (object.getObjValAs? String "kind").toOption == some "CustomResourceDefinition"

def generate (dependencies : Dependencies) (lock : List (String × List Artifact)) (cache output : System.FilePath) :
    IO (List String) := do
  if ← output.pathExists then IO.FS.removeDirAll output
  IO.FS.createDirAll output
  let mut modules := #[]
  for (name, d) in dependencies.entries.entries do
    let some artifacts := lock.lookup name | throw <| .userError s!"{name} is not in togepi.lock; run togepi update"
    let moduleName := s!"Vendor.{Codegen.pascal name}"
    let directory := output / Codegen.pascal name
    let paths ← artifacts.mapM (cachedArtifact cache)
    let (texts, bundled) ← match d.source with
      | .helm .. => do
        let crds ← paths.flatMapM fun path => chartCrds path (cache / "chart")
        pure (crds, false)
      | _ => do pure (← paths.mapM IO.FS.readFile, true)
    let text := "\n---\n".intercalate texts
    let objects ← IO.ofExcept (Yaml.parse text)
    for crd in objects.filter isCrd do
      let (kind, source) ← IO.ofExcept ((Codegen.crdModule moduleName crd).mapError (s!"{name}: {·}"))
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / s!"{kind}.lean") source
      modules := modules.push s!"{moduleName}.{kind}"
    if bundled then
      let source ← IO.ofExcept ((Codegen.bundleModule moduleName text objects d.substituteVars).mapError (s!"{name}: {·}"))
      IO.FS.writeFile (output / s!"{Codegen.pascal name}.lean") source
      modules := modules.push moduleName
  IO.FS.writeFile (output.withExtension "lean") (String.join (modules.toList.map (s!"import {·}\n")))
  return modules.toList

end Togepi
