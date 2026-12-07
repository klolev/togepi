import Togepi
open Lean Togepi

def usage : String :=
  "usage: togepi export <manifest>\n  <manifest> is the full name of a Manifest, e.g. Infra.prod; build its module first"

def findModule (decl : Name) : IO (Option Name) := do
  let mut module := decl.getPrefix
  while !module.isAnonymous do
    if ← (try (← findOLean module).pathExists catch _ => pure false) then return some module
    module := module.getPrefix
  return none

unsafe def loadManifest (decl : Name) : IO Manifest := do
  initSearchPath (← findSysroot)
  let some module ← findModule decl
    | throw <| .userError s!"no built module contains {decl}; run `lake build` first"
  enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  let some info := env.find? decl | throw <| .userError s!"{decl} not found in {module}"
  unless info.type == .const ``Manifest [] do
    throw <| .userError s!"{decl} is a {info.type}, not a Manifest"
  IO.ofExcept <| env.evalConst Manifest {} decl

unsafe def exportManifest (name : String) : IO UInt32 := do
  try
    IO.print (← loadManifest name.toName).toYaml
    return 0
  catch e =>
    IO.eprintln s!"togepi: {e}"
    return 1

unsafe def main : List String → IO UInt32
  | ["export", name] => exportManifest name
  | _ => do IO.eprintln usage; return 1
