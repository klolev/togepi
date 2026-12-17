import Togepi
import Togepi.Generate
import Togepi.Cluster
import Togepi.Deployed
import Togepi.Supply
open Lean Togepi

def usage : String :=
  "usage:\n  togepi init <name>              create a new project in ./<name>\n  togepi update <dependencies>    resolve Dependencies into togepi.lock and generate Vendor/, e.g. togepi update MyInfra.dependencies\n  togepi generate <dependencies>  regenerate Vendor/ from togepi.lock\n  togepi prune <dependencies> <manifest>...\n                                  drop kept CRD versions that no cluster of those manifests runs\n  togepi export <manifest>        print a built Manifest as YAML (or --json), e.g. togepi export MyInfra.prod\n  togepi plan <manifest> [<revisions>]\n                                  show what a change does, like git diff: no revision compares the working tree with HEAD,\n                                  <rev> the working tree with rev, <a> <b> or <a>..<b> two commits, <a>...<b> b with where it\n                                  branched from a; --deployed compares the working tree with what each cluster runs;\n                                  --format markdown writes it for a pull request comment\n  togepi diff <manifest>          show what apply would change in each cluster\n  togepi apply <manifest>         apply a Manifest and prune the objects it no longer contains,\n                                  after asking for the inputs nobody supplied yet\n  togepi supply <manifest> [<input>]\n                                  give the manifest its inputs: the missing ones, or one by name like prod/web or prod/web.replicas;\n                                  --stdin reads that one value, --from <file> reads several as YAML, --template prints that YAML empty\n\ndiff, plan, apply and supply reach named clusters through togepi.clusters.yaml (or $TOGEPI_CLUSTERS), which maps names to a context and kubeconfig:\n  prod:\n    context: prod-admin\n    kubeconfig: /path/to/kubeconfig\nmanifests without cluster blocks use the current context, or --context <name>\napply checks against what each cluster records, or with --against <revision> against that revision"

def libraryName (project : String) : String :=
  String.join <| (project.splitOn "-").map fun part => part.capitalize

def validProjectName (name : String) : Bool :=
  (name.toList.head?.map Char.isAlpha).getD false
    && name.toList.all fun c => c.isAlphanum || c == '-'

def ignored (path : System.FilePath) : Bool :=
  path.fileName == some ".lake" || path.fileName == some "lake-manifest.json"

def togepiRepository : String := "https://github.com/klolev/togepi"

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
    IO.FS.writeFile target (text.replace "path = \"..\"" s!"git = \"{togepiRepository}\"\nrev = \"main\"")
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

unsafe def load (α : Type) (typeName : Name) (decl : Name) : IO α := do
  initSearchPath (← findSysroot)
  let modules ← projectModules
  if modules.isEmpty then throw <| .userError "no built modules in this project; run `lake build` first"
  let some module ← definingModule decl modules
    | throw <| .userError s!"{decl} not found in this project's built modules; run `lake build` first"
  enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  let some info := env.find? decl | throw <| .userError s!"{decl} not found in {module}"
  unless info.type == .const typeName [] do
    throw <| .userError s!"{decl} is a {info.type}, not a {typeName.getString!}"
  IO.ofExcept <| env.evalConst α {} decl

unsafe def loadBuilt (name : String) : IO Manifest := do
  let check ← IO.Process.output { cmd := "lake", args := #["build", "--no-build"] }
  unless check.exitCode == 0 do throw <| .userError "the build is out of date: run lake build first"
  load Manifest ``Manifest name.toName

unsafe def reporting (action : IO Unit) : IO UInt32 := do
  try
    action
    return 0
  catch e =>
    IO.eprintln s!"togepi: {e}"
    return 1

unsafe def exportManifest (name : String) : IO UInt32 := reporting do
  IO.print (← loadBuilt name).toYaml

unsafe def exportJson (name : String) : IO UInt32 := reporting do
  IO.println (← loadBuilt name).exported.compress

def formatted : List String → Option (Bool × List String)
  | "--format" :: "markdown" :: rest => (formatted rest).map fun (_, flags) => (true, flags)
  | "--format" :: "text" :: rest => (formatted rest).map fun (_, flags) => (false, flags)
  | "--format" :: _ => none
  | flag :: rest => (formatted rest).map fun (markdown, flags) => (markdown, flag :: flags)
  | [] => some (false, [])

unsafe def planManifest (name : String) (flags : List String) : IO UInt32 := do
  let some (markdown, flags) := formatted flags | IO.eprintln usage; return 1
  if flags.any (·.startsWith "--") && !flags.head?.any (· == "--deployed") then
    IO.eprintln usage
    return 1
  let mut refused := false
  try
    let manifest ← loadBuilt name
    let planned ← match flags with
      | ["--deployed"] => do manifest.plan name (← Connections.load none) none
      | ["--deployed", "--context", context] => do manifest.plan name (← Connections.load (some context)) none
      | revisions => manifest.planBetween name revisions
    IO.print (if markdown then planned.markdown name else planned.report)
    refused := !planned.problems.isEmpty
  catch e =>
    IO.eprintln s!"togepi: {e}"
    return 1
  return if refused then 1 else 0

def cache : System.FilePath := ".lake" / "togepi" / "artifacts"

def historyFile : System.FilePath := "togepi.history.json"

def currentLock : IO (List (String × LockEntry)) := do
  if ← System.FilePath.pathExists "togepi.lock" then readLock "togepi.lock" else return []

def buildModule (module : Name) (failure : String) : IO Unit := do
  let build ← IO.Process.output { cmd := "lake", args := #["build", toString module] }
  let lines := (build.stdout ++ build.stderr).splitOn "\n" |>.filter fun line => !line.startsWith "trace: "
  unless build.exitCode == 0 do throw <| .userError s!"{failure}\n{"\n".intercalate lines}"

unsafe def loadDependencies (name : String) : IO Dependencies := do
  let module ← match ← definingModule name.toName (← projectModules) with
    | some module => pure module
    | none => do
      discard <| IO.Process.output { cmd := "lake", args := #["build"] }
      let some module ← definingModule name.toName (← projectModules)
        | throw <| .userError s!"{name} not found in this project's built modules; see what lake build says"
      pure module
  buildModule module s!"{module} doesn't build:"
  load Dependencies ``Dependencies name.toName

def generateVendor (dependencies : Dependencies) : IO Unit := do
  let modules ← generate dependencies (← currentLock) cache "Vendor" (← History.read historyFile)
  IO.println s!"generated {modules.length} modules in Vendor/"

unsafe def update (name : String) : IO UInt32 := reporting do
  let dependencies ← loadDependencies name
  let previous ← currentLock
  let locked ← resolveAll dependencies cache
  IO.FS.writeFile "togepi.lock" (lockfileYaml locked name)
  for (name, l) in locked do
    IO.println s!"{name} {l.requested} → {l.resolved.version} ({l.artifacts.length} files)"
  History.write historyFile
    (← advanceHistory dependencies previous (← readLock "togepi.lock") (← History.read historyFile) cache)
  generateVendor dependencies

unsafe def prune (name : String) (manifests : List String) : IO UInt32 := reporting do
  let dependencies ← loadDependencies name
  let some repository ← Repository.current
    | throw <| .userError "this project isn't committed to git, so togepi can't tell which versions are deployed"
  if manifests.isEmpty then
    throw <| .userError "name the manifests whose clusters run these dependencies: togepi prune <dependencies> <manifest>..."
  let connections ← Connections.load none
  let clusters ← manifests.flatMapM fun manifest => do
    let manifest ← load Manifest ``Manifest manifest.toName
    let connections := manifest.connect connections
    let (reached, unreachable) ← connections.reachAll (manifest.targets (← manifest.resolve connections).objects)
    unless unreachable.isEmpty do
      throw <| .userError s!"can't tell which versions run while waiting for {", ".intercalate unreachable}"
    return reached.map (·.2)
  let records ← (clusters.foldl (fun seen cluster => if seen.any (toString · == toString cluster) then seen else seen ++ [cluster]) []).flatMapM fun cluster => do
    return (← cluster.recordedCommits).map fun (record, commit) => (s!"{record} on {cluster}", commit)
  if records.isEmpty then
    throw <| .userError "nothing is recorded as deployed on those clusters, so pruning would remove every kept version"
  if let some (record, _) := records.find? (·.2.isEmpty) then
    throw <| .userError s!"{record} was applied from uncommitted changes, so togepi can't tell which versions it runs"
  let used ← records.flatMapM fun (record, commit) => do
    unless ← available commit do
      throw <| .userError s!"{record} names {commit.take 12}, which isn't in this repository: fetch it first"
    let some text ← gitOutput #["show", s!"{commit}:{repository.project}togepi.lock"] | return []
    return (← parseLock text s!"togepi.lock at {commit.take 12}").map fun (dependency, entry) => (dependency, entry.version)
  let (kept, removed) ← pruneHistory dependencies (← readLock "togepi.lock") used (← History.read historyFile) cache
  if removed.isEmpty then
    IO.println "every kept version is still deployed"
    return
  History.write historyFile kept
  for (dependency, version) in removed do IO.println s!"removed {dependency} {version}"
  generateVendor dependencies

unsafe def regenerate (name : String) : IO UInt32 := reporting do
  generateVendor (← loadDependencies name)

unsafe def reconcile (action : Manifest → String → Connections → IO String) (name : String)
    (context : Option String := none) : IO UInt32 := reporting do
  IO.print (← action (← loadBuilt name) name (← Connections.load context))

def options : List String → Option (Option String × Option String)
  | [] => some (none, none)
  | "--context" :: context :: rest => do let (_, against) ← options rest; return (some context, against)
  | "--against" :: revision :: rest => do let (context, _) ← options rest; return (context, some revision)
  | _ => none

unsafe def applyManifest (name : String) (context against : Option String) : IO UInt32 := reporting do
  let manifest ← loadBuilt name
  let connections ← Connections.load context
  IO.print (← manifest.deploy name connections against (← Supply.askMissing manifest connections))

def supplyOptions : List String → Option Supply.Options
  | [] => some {}
  | "--stdin" :: rest => do return { ← supplyOptions rest with stdin := true }
  | "--template" :: rest => do return { ← supplyOptions rest with template := true }
  | "--from" :: file :: rest => do return { ← supplyOptions rest with file := some file }
  | "--context" :: context :: rest => do return { ← supplyOptions rest with context := some context }
  | name :: rest => do
    guard !(name.startsWith "--")
    return { ← supplyOptions rest with name := some name }

unsafe def supplyManifest (name : String) (options : Supply.Options) : IO UInt32 := reporting do
  Supply.run (← loadBuilt name) name (← Connections.load options.context) options

unsafe def main : List String → IO UInt32
  | ["init", project] => initProject project
  | ["update", name] => update name
  | ["generate", name] => regenerate name
  | "prune" :: name :: manifests => prune name manifests
  | ["export", name] => exportManifest name
  | ["export", name, "--json"] => exportJson name
  | ["diff", name] => reconcile Manifest.diff name
  | ["diff", name, "--context", context] => reconcile Manifest.diff name context
  | "plan" :: name :: flags => planManifest name flags
  | "apply" :: name :: flags => match options flags with
    | some (context, against) => applyManifest name context against
    | none => do IO.eprintln usage; return 1
  | "supply" :: name :: flags => match supplyOptions flags with
    | some options => supplyManifest name options
    | none => do IO.eprintln usage; return 1
  | _ => do IO.eprintln usage; return 1
