module

public import Togepi.Deployed

@[expose] public section

open Lean (Json toJson)

namespace Togepi.Supply

def label (external : External) : String :=
  "/".intercalate ((external.cluster.map (·.name)).toList ++ external.id.ns.toList ++ [external.id.name])

/-- The inputs a name like `prod/web` or `prod/web.replicas` stands for. -/
def selected (inputs : List External) (name : String) : List (External × Option String) :=
  inputs.flatMap fun input =>
    let names := label input :: (if input.cluster.isSome then [label { input with cluster := none }] else [])
    names.flatMap fun known =>
      (if known == name then [(input, none)] else []) ++ input.fields.filterMap fun field =>
        if s!"{known}.{field.name}" == name then some (input, some field.name) else none

def select (inputs : List External) (name : String) : Except String (External × Option String) :=
  match selected inputs name with
  | [found] => pure found
  | [] => throw s!"{name} isn't an input of this manifest: {if inputs.isEmpty then "it has none" else s!"it has {", ".intercalate (inputs.map label)}"}"
  | several => throw s!"{name} is in more than one cluster: use {" or ".intercalate (several.map fun (input, _) => label input)}"

def merged (stored : List (String × String)) (answers : List (String × String)) : List (String × String) :=
  stored.filter (fun (key, _) => !answers.any (·.1 == key)) ++ answers

def template (inputs : List External) : String :=
  String.join <| inputs.map fun input =>
    s!"{label input}:\n" ++ String.join (input.fields.map fun field =>
      s!"  {field.name}: # {field.expects}{if field.optional then ", optional" else ""}\n")

def parse (inputs : List External) (text : String) : Except String Supplied := do
  let documents ← Yaml.parse text (plainAsText := true)
  let .obj entries := documents.head?.getD (Json.mkObj []) | throw "it should map each input to its values"
  entries.toList.mapM fun (name, values) => do
    let (input, none) ← select inputs name | throw s!"{name} should be an input, with its values below it"
    let .obj values := values | throw s!"{name} should have its values below it"
    let pairs ← (values.toList.filter (·.2 != .null)).mapM fun (key, value) => do
      unless input.fields.any (·.name == key) do throw s!"{name} has no {key}"
      let .str text := value | throw s!"{name}.{key} should be a single value"
      return (key, text)
    return (input, pairs)

def ask (prompt : String) (hidden : Bool) : IO String := do
  let echo (setting : String) : IO Unit := do
    let child ← IO.Process.spawn { cmd := "stty", args := #[setting], stdin := .inherit }
    discard child.wait
  IO.print prompt
  (← IO.getStdout).flush
  if hidden then echo "-echo"
  try
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then throw <| .userError "cancelled"
    return (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
  finally
    if hidden then
      echo "echo"
      IO.println ""

partial def askField (field : KeyField) (current : Option String) : IO (Option String) := do
  let shown := match current with
    | some _ => if field.sensitive then " [unchanged]" else s!" [{current.getD ""}]"
    | none => if field.optional then " [unset]" else ""
  let kind := if field.sensitive then "hidden" else field.expects
  let answer ← ask s!"  {field.name} ({kind}){shown}: " field.sensitive
  if answer.isEmpty then
    if current.any field.accepts then return current
    if field.optional then return none
    IO.println s!"  {field.name} is needed"
    askField field current
  else if field.accepts answer then return some answer
  else
    IO.println s!"  {field.name} should be {field.expects}"
    askField field current

def askInput (input : External) (stored : List (String × String)) (only : Option String := none) : IO (List (String × String)) := do
  IO.println (label input)
  input.fields.foldlM (init := stored) fun pairs field => do
    if only.any (· != field.name) then return pairs
    match ← askField field (stored.lookup field.name) with
    | some answer => return merged pairs [(field.name, answer)]
    | none => return pairs

/-- Asks for every input nobody supplied yet, if someone is there to answer. -/
def askMissing (manifest : Manifest) (connections : Connections) : IO Supplied := do
  unless ← (← IO.getStdin).isTty do return []
  (← manifest.missing connections).mapM fun missing => do
    return (missing.external, ← askInput missing.external missing.stored)

structure Effect where
  changes : List Migration.Change := []
  restarted : List String := []
  problems : List String := []

def Effect.describe (effect : Effect) : String :=
  String.join (effect.changes.map fun change =>
      s!"{change.describe}{if change.action matches .update then s!": {", ".intercalate change.detail}" else ""}\n")
    ++ String.join (effect.restarted.map (s!"restart {·}\n"))

/-- What new values do to the manifest, compared with the ones in use. -/
def effect (manifest : Manifest) (connections : Connections) (supplied : Supplied) : IO Effect := do
  let before ← manifest.resolve connections
  let after ← manifest.resolve connections supplied
  let state (resolution : Resolution) := Migration.stateOfObjects (resolution.objects.filter (·.external.isNone)) manifest.parents
  let readable := before.waiting.isEmpty && before.problems.isEmpty
  let comparison := if readable then Migration.compare manifest.acknowledged (state before) (state after) else {}
  let restarted := (after.objects.filter fun o => o.restartOnChange
    && (references o).any fun id => supplied.any fun (external, _) => external.id == id && external.cluster == o.cluster).map fun o =>
      (Migration.Key.describe (o.cluster.map (·.name), o.id.unversioned))
  return { changes := comparison.steps, restarted := if readable then restarted else [], problems := after.problems ++ comparison.problems }

def save (manifest : Manifest) (connections : Connections) (supplied : Supplied) : IO Unit := do
  let connections := manifest.connect connections
  for (external, pairs) in supplied do
    let nowhere : IO.Error := .userError s!"{label external} has nowhere to go yet: apply creates its namespace and asks for it"
    let some cluster ← connections.reach external.cluster | throw nowhere
    let cluster ← cluster.materialize
    if let some ns := external.id.ns then
      unless (← cluster.deployed ⟨⟨"", "v1", "Namespace"⟩, ns, none⟩).isSome do throw nowhere
    discard <| cluster.run ("apply" :: "--force-conflicts" :: serverSideArgs).toArray (Json.toYamlDocuments [storing external.id pairs])
    IO.println s!"saved {label external}"

/-- Rolls out with the version that's deployed, so nothing unfinished goes along. -/
def rollOut (manifest : Manifest) (owner : String) (connections : Connections) (context : Option String) (supplied : Supplied) : IO Unit := do
  let later (reason : String) : IO Unit := IO.println s!"{reason}: run togepi apply to use the new values"
  let some repository ← Repository.current | later "this project isn't committed to git"
  let connections := manifest.connect connections
  let clusters := (supplied.map (·.1.cluster)).eraseDups
  let commits ← clusters.filterMapM fun cluster => do
    let some kubeconfig ← connections.reach cluster | return none
    kubeconfig.recordedCommit owner
  match commits.eraseDups with
  | [] => later "nothing is deployed yet"
  | [commit] =>
    if commit.isEmpty then return ← later "what's deployed has uncommitted changes"
    unless ← available commit do return ← later s!"what's deployed is {commit.take 12}, which isn't in this repository"
    if repository.clean && repository.head == commit then
      IO.print (← manifest.deploy owner connections)
      return
    let deployed ← exportedAt repository commit owner
    let uses (external : External) := (elements deployed).any fun item =>
      item.getObjValD "input" == Json.bool true && item.getObjValD "cluster" == toJson (external.cluster.map (·.name))
        && ObjectId.ofJson? (item.getObjValD "object") == some external.id
    unless supplied.any (uses ·.1) do return ← later s!"{commit.take 12}, which is deployed, doesn't use them yet"
    let clustersFile ← do
      let path := ((← IO.getEnv "TOGEPI_CLUSTERS").map System.FilePath.mk).getD connectionsFile
      if ← path.pathExists then pure (some (← IO.FS.realPath path).toString) else pure none
    (← IO.getStdout).flush
    repository.at commit owner fun project => do
      let child ← IO.Process.spawn
        { cmd := "lake", args := #["exe", "togepi", "apply", owner] ++ (context.map (#["--context", ·])).getD #[], cwd := project, stdin := .null
          env := #[("TOGEPI_CLUSTERS", clustersFile)] }
      unless (← child.wait) == 0 do throw <| .userError "the values are saved, but rolling them out failed"
  | several => later s!"the clusters run different commits ({", ".intercalate (several.map fun commit => (commit.take 12).toString)})"

structure Options where
  name : Option String := none
  stdin : Bool := false
  file : Option String := none
  template : Bool := false
  context : Option String := none

def run (manifest : Manifest) (owner : String) (connections : Connections) (options : Options) : IO Unit := do
  let inputs := manifest.inputs
  if options.template then return ← IO.print (template inputs)
  let stored (external : External) : IO (List (String × String)) :=
    return ((← (manifest.connect connections).stored external).bind storedPairs).getD []
  let chosen ← options.name.mapM fun name => IO.ofExcept ((select inputs name).mapError IO.userError)
  let supplied : Supplied ← match options.file, chosen with
    | some file, _ => do
      let text ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
      let answers ← IO.ofExcept ((parse inputs text).mapError (IO.userError s!"can't read {file}: {·}"))
      answers.mapM fun (external, pairs) => return (external, merged (← stored external) pairs)
    | none, some (external, key) =>
      if options.stdin then do
        let some key := key <|> (match external.fields with | [field] => some field.name | _ => none)
          | throw <| .userError s!"--stdin gives one value, so name it: {label external}.<{"|".intercalate (external.fields.map (·.name))}>"
        let text ← (← IO.getStdin).readToEnd
        let text := if text.endsWith "\n" && (text.splitOn "\n").length == 2 then (text.dropEnd 1).toString else text
        return ← finish [(external, merged (← stored external) [(key, text)])]
      else do
        let answered ← askInput external (← stored external) key
        pure [(external, answered)]
    | none, none =>
      if options.stdin then throw <| .userError "--stdin gives one value, so name the input"
      else do
        let missing ← manifest.missing connections
        if missing.isEmpty then
          IO.println s!"nothing is missing{if inputs.isEmpty then "" else s!"; to change a value, name it: {", ".intercalate (inputs.map label)}"}"
        unless missing.isEmpty || (← (← IO.getStdin).isTty) do
          throw <| .userError s!"these inputs need a value:\n  {"\n  ".intercalate (missing.map (·.describe))}"
        askMissing manifest connections
  finish supplied
where
  finish (supplied : Supplied) : IO Unit := do
    if supplied.isEmpty then return
    let incomplete ← supplied.filterMapM fun (external, pairs) => do
      let (keys, unreadable) := external.faults (some (storing external.id pairs))
      unless unreadable.isEmpty do throw <| .userError s!"nothing was saved: {label external}: {"; ".intercalate unreadable}"
      return if keys.isEmpty then none else some s!"{label external} still needs {", ".intercalate keys}"
    unless incomplete.isEmpty do
      save manifest connections supplied
      for line in incomplete do IO.println line
      return
    let effect ← effect manifest connections supplied
    unless effect.problems.isEmpty do
      throw <| .userError s!"nothing was saved, because the new values break the manifest:\n  {"\n  ".intercalate effect.problems}"
    IO.print effect.describe
    if ← (← IO.getStdin).isTty then
      unless ["y", "yes"].contains (← ask "Save and roll out? [y/N] " false).toLower do
        IO.println "nothing was saved"
        return
    save manifest connections supplied
    rollOut manifest owner connections options.context supplied

end Togepi.Supply
