import Togepi
open Lean Togepi

def usage : String :=
  "usage:\n  togepi init <name>         create a new project in ./<name>\n  togepi export <manifest>   print a built Manifest as YAML, e.g. togepi export MyInfra.prod"

def libraryName (project : String) : String :=
  String.join <| (project.splitOn "-").map fun part => part.capitalize

def validProjectName (name : String) : Bool :=
  (name.toList.head?.map Char.isAlpha).getD false
    && name.toList.all fun c => c.isAlphanum || c == '-'

def ignored (path : System.FilePath) : Bool :=
  path.fileName == some ".lake" || path.fileName == some "lake-manifest.json"

def initProject (project : String) : IO UInt32 := do
  unless validProjectName project do
    IO.eprintln s!"togepi: invalid project name {project}: use letters, digits and '-', starting with a letter"
    return 1
  let dir : System.FilePath := project
  if ← dir.pathExists then
    IO.eprintln s!"togepi: {dir} already exists"
    return 1
  let togepi := (← IO.appPath).parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)
  let some togepi := togepi | IO.eprintln "togepi: can't locate the togepi sources"; return 1
  let togepi ← IO.FS.realPath togepi
  let scaffolding := togepi / "scaffolding"
  let library := libraryName project
  let rename (text : String) := text.replace "Scaffold" library |>.replace "scaffold" project
  for source in ← scaffolding.walkDir (enter := fun path => pure !ignored path) do
    if ignored source || (← source.isDir) then continue
    let relative := (source.toString.drop (scaffolding.toString.length + 1)).toString
    let target := dir / rename relative
    if let some parent := target.parent then IO.FS.createDirAll parent
    let text := rename (← IO.FS.readFile source)
    IO.FS.writeFile target (text.replace "path = \"..\"" s!"path = \"{togepi}\"")
  IO.FS.writeFile (dir / "lean-toolchain") s!"leanprover/lean4:v{Lean.versionString}\n"
  IO.println s!"created {project}\n  cd {project} && lake build && lake exe togepi export {library}.prod"
  return 0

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
  | ["init", project] => initProject project
  | ["export", name] => exportManifest name
  | _ => do IO.eprintln usage; return 1
