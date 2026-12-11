import Togepi
import Togepi.Generate
import Togepi.Cluster
import Togepi.Deployed
open Lean Togepi

def usage : String :=
  "usage:\n  togepi init <name>              create a new project in ./<name>\n  togepi update <dependencies>    resolve Dependencies into togepi.lock and generate Vendor/, e.g. togepi update MyInfra.dependencies\n  togepi generate <dependencies>  regenerate Vendor/ from togepi.lock\n  togepi prune <dependencies>     drop kept CRD versions that no deployed commit uses\n  togepi export <manifest>        print a built Manifest as YAML (or --json), e.g. togepi export MyInfra.prod\n  togepi plan <manifest>          compare a Manifest with its deployed commit (or --against <revision>)\n  togepi diff <manifest>          show what apply would change in the current kubeconfig context\n  togepi apply <manifest>         apply a Manifest and prune the objects it no longer contains\n\ndiff, plan and apply take --context <name> to pick a kubeconfig context for manifests without kubeconfig blocks"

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
  let scaffolding := togepi / "Scaffolding"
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

def projectModules : IO (Array (Name × System.FilePath)) := do
  let root : System.FilePath := ".lake" / "build" / "lib" / "lean"
  unless ← root.pathExists do return #[]
  (← root.walkDir).filterMapM fun file => do
    if file.extension != some "olean" then return none
    let relative := (file.withExtension "").toString.drop (root.toString.length + 1) |>.toString
    unless ← (System.FilePath.mk relative).addExtension "lean" |>.pathExists do return none
    return some ((relative.splitOn "/").foldl Name.str .anonymous, file)

unsafe def definingModule (decl : Name) (modules : Array (Name × System.FilePath)) : IO (Option Name) := do
  for (module, olean) in modules do
    let (data, region) ← readModuleData olean
    let found := data.constNames.contains decl
    region.free
    if found then return some module
  return none

unsafe def environment (decl : Name) (vendor : Bool := false) : IO Environment := do
  initSearchPath (← findSysroot)
  let modules ← projectModules
  if modules.isEmpty then throw <| .userError "no built modules in this project; run `lake build` first"
  let some module ← definingModule decl modules
    | throw <| .userError s!"{decl} not found in this project's built modules; run `lake build` first"
  enableInitializersExecution
  let extra : Array Import := if vendor && modules.any (·.1 == `Vendor) then #[{ module := `Vendor }] else #[]
  importModules ((#[{ module }] : Array Import) ++ extra) {} (loadExts := true)

unsafe def evaluate (env : Environment) (α : Type) (typeName : Expr) (decl : Name) : IO α := do
  let some info := env.find? decl | throw <| .userError s!"{decl} not found"
  unless info.type == typeName do
    throw <| .userError s!"{decl} is a {info.type}, not a {typeName}"
  IO.ofExcept <| env.evalConst α {} decl

unsafe def load (α : Type) (typeName : Name) (decl : Name) : IO α := do
  evaluate (← environment decl) α (.const typeName []) decl

unsafe def loadWithRetained (decl : Name) : IO (Manifest × List Retained) := do
  let env ← environment decl (vendor := true)
  let manifest ← evaluate env Manifest (.const ``Manifest []) decl
  if (env.find? `Vendor.retained).isNone then return (manifest, [])
  return (manifest, ← evaluate env (List Retained) (mkApp (.const ``List [0]) (.const ``Retained [])) `Vendor.retained)

unsafe def reporting (action : IO Unit) : IO UInt32 := do
  try
    action
    return 0
  catch e =>
    IO.eprintln s!"togepi: {e}"
    return 1

unsafe def exportManifest (name : String) : IO UInt32 := reporting do
  IO.print (← load Manifest ``Manifest name.toName).toYaml

unsafe def exportJson (name : String) : IO UInt32 := reporting do
  IO.println (← load Manifest ``Manifest name.toName).exported.compress

unsafe def planManifest (name : String) (context against : Option String) : IO UInt32 := do
  let mut refused := false
  try
    let (manifest, retained) ← loadWithRetained name.toName
    match ← manifest.plan name context against retained with
    | none => throw <| .userError "no deployed commit is recorded and no --against revision was given"
    | some planned =>
      IO.print planned.report
      refused := !planned.problems.isEmpty
  catch e =>
    IO.eprintln s!"togepi: {e}"
    return 1
  return if refused then 1 else 0

def cache : System.FilePath := ".lake" / "togepi" / "artifacts"

def historyFile : System.FilePath := "togepi.history.json"

def generateVendor (dependencies : Dependencies) : IO Unit := do
  let modules ← generate dependencies (← readLock "togepi.lock") cache "Vendor" (← History.read historyFile)
  IO.println s!"generated {modules.length} modules in Vendor/"

unsafe def update (name : String) : IO UInt32 := reporting do
  let dependencies ← load Dependencies ``Dependencies name.toName
  let previous ← if ← System.FilePath.pathExists "togepi.lock" then readLock "togepi.lock" else pure []
  let locked ← resolveAll dependencies cache
  IO.FS.writeFile "togepi.lock" (lockfileYaml locked)
  for (name, l) in locked do
    IO.println s!"{name} {l.requested} → {l.resolved.version} ({l.artifacts.length} files)"
  History.write historyFile
    (← advanceHistory dependencies previous (← readLock "togepi.lock") (← History.read historyFile) cache)
  generateVendor dependencies

unsafe def prune (name : String) : IO UInt32 := reporting do
  let dependencies ← load Dependencies ``Dependencies name.toName
  let some repository ← Repository.current
    | throw <| .userError "this project isn't committed to git, so togepi can't tell which versions are deployed"
  fetchDeployed
  let commits := ((← git #["for-each-ref", "--format=%(objectname)", "refs/togepi/deployed"]).splitOn "\n").filter (!·.isEmpty)
  if commits.isEmpty then
    throw <| .userError "nothing is recorded as deployed, so pruning would remove every kept version; apply first"
  let used ← commits.mapM fun commit => do
    let some text ← gitOutput #["show", s!"{commit}:{repository.project}togepi.lock"] | return []
    return (← parseLock text s!"togepi.lock at {commit.take 12}").map fun (dependency, entry) => (dependency, entry.version)
  let (kept, removed) ← pruneHistory dependencies (← readLock "togepi.lock") used.flatten (← History.read historyFile) cache
  if removed.isEmpty then
    IO.println "every kept version is still deployed"
    return
  History.write historyFile kept
  for (dependency, version) in removed do IO.println s!"removed {dependency} {version}"
  generateVendor dependencies

unsafe def regenerate (name : String) : IO UInt32 := reporting do
  generateVendor (← load Dependencies ``Dependencies name.toName)

unsafe def reconcile (action : Manifest → String → Option String → IO String) (name : String)
    (context : Option String := none) : IO UInt32 := reporting do
  IO.print (← action (← load Manifest ``Manifest name.toName) name context)

unsafe def deploy (name : String) (context : Option String) : IO UInt32 := reporting do
  let (manifest, retained) ← loadWithRetained name.toName
  IO.print (← manifest.deploy name context retained)

unsafe def main : List String → IO UInt32
  | ["init", project] => initProject project
  | ["update", name] => update name
  | ["generate", name] => regenerate name
  | ["prune", name] => prune name
  | ["export", name] => exportManifest name
  | ["export", name, "--json"] => exportJson name
  | ["plan", name] => planManifest name none none
  | ["plan", name, "--against", revision] => planManifest name none revision
  | ["plan", name, "--context", context] => planManifest name context none
  | ["diff", name] => reconcile Manifest.diff name
  | ["diff", name, "--context", context] => reconcile Manifest.diff name context
  | ["apply", name] => deploy name none
  | ["apply", name, "--context", context] => deploy name context
  | _ => do IO.eprintln usage; return 1
