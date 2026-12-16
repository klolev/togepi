module

public import Togepi.Helm.Package

@[expose] public section

open Lean (Json)

namespace Togepi

open Template (Expression Node Parsed)
open Helm (Package)

inductive Shape
  | node (opened : Bool) (fields : List (String × Shape))
  deriving Inhabited, Repr

namespace Shape

def empty : Shape := node false []

def opened : Shape → Bool
  | node opened _ => opened

def fields : Shape → List (String × Shape)
  | node _ fields => fields

def adjust (change : Shape → Shape) : List String → Shape → Shape
  | [], shape => change shape
  | name :: rest, node opened fields =>
    if fields.any (·.1 == name) then
      node opened (fields.map fun (field, shape) => (field, if field == name then adjust change rest shape else shape))
    else node opened (fields ++ [(name, adjust change rest empty)])

partial def addKeys (json : Json) (shape : Shape) : Shape :=
  match json with
  | .obj entries => entries.toList.foldl (fun shape (name, value) => shape.adjust (addKeys value) [name]) shape
  | _ => shape

end Shape

namespace Reader

inductive Origin
  | root (chart : List String)
  | values (chart : List String)
  | files (chart : List String)
  | file (chart : List String) (name : String)
  | path (path : List String)
  | record (fields : List (String × List Origin))
  | text (value : String)
  deriving BEq, Inhabited, Repr

abbrev Origins := List Origin

structure Reading where
  shape : Shape := .empty
  variables : List (String × Origins) := []
  visited : List (String × Origins) := []

structure Sources where
  definitions : List (String × List Node)
  files : List (List String × String × String)

abbrev ReadM := ReaderT Sources (StateT Reading (Except String))

def join (first second : Origins) : Origins := first ++ second.filter (!first.contains ·)

def joined (all : List Origins) : Origins := all.foldl join []

partial def release (origins : Origins) : ReadM Unit :=
  for origin in origins do
    match origin with
    | .path path => modify fun s => { s with shape := s.shape.adjust (fun shape => .node true shape.fields) path }
    | .record fields => for (_, value) in fields do release value
    | _ => pure ()

def select (origins : Origins) (name : String) : ReadM Origins := do
  let found ← origins.mapM fun origin => do
    match origin with
    | .root chart => return if name == "Values" then [.values chart] else if name == "Files" then [.files chart] else []
    | .values chart => read (if name == "global" then [name] else chart ++ [name])
    | .path path => read (path ++ [name])
    | .record fields => return (fields.lookup name).getD []
    | _ => return []
  return joined found
where
  read (path : List String) : ReadM Origins := do
    modify fun s => { s with shape := s.shape.adjust id path }
    return [.path path]

def selectAny (origins keys : Origins) : ReadM Origins := do
  let names := keys.filterMap fun | .text name => some name | _ => none
  if names.isEmpty then
    release origins
    return []
  return joined (← names.mapM (select origins))

def elements (origins : Origins) : ReadM Origins := do
  release (origins.filter fun | .record _ => false | _ => true)
  return joined (origins.flatMap fun | .record fields => fields.map (·.2) | _ => [])

def numbered (items : List Origins) : Origins := [.record (items.zipIdx.map fun (item, index) => (toString index, item))]

def declare (name : String) (value : Origins) : ReadM Unit :=
  modify fun s => { s with variables := (name, value) :: s.variables }

def update (name : String) (change : Origins → Origins) : ReadM Unit :=
  modify fun s => { s with variables := updated s.variables }
where
  updated : List (String × Origins) → List (String × Origins)
    | (current, value) :: rest => if current == name then (name, change value) :: rest else (current, value) :: updated rest
    | [] => []

def within (action : ReadM Unit) : ReadM Unit := do
  let depth := (← get).variables.length
  action
  modify fun s => { s with variables := s.variables.drop (s.variables.length - depth) }

def withField (key : String) (value : Origins) : Origin → Origin
  | .record fields => .record ((key, join ((fields.lookup key).getD []) value) :: fields.filter (·.1 != key))
  | origin => origin

def tests : List String :=
  ["not", "eq", "ne", "lt", "le", "gt", "ge", "empty", "kindIs", "kindOf", "typeIs", "typeOf", "typeIsLike", "fail"]

def forwarding : List String :=
  ["default", "coalesce", "or", "and", "ternary", "required", "deepCopy", "mustDeepCopy", "merge", "mustMerge",
   "mergeOverwrite", "mustMergeOverwrite"]

mutual

partial def evaluate (dot : Origins) : Expression → ReadM Origins
  | .dot => pure dot
  | .constant _ => pure []
  | .group value => evaluate dot value
  | .text value => pure [.text value]
  | .variable name => return ((← get).variables.lookup name).getD []
  | .field target name => do select (← evaluate dot target) name
  | .invoke (.field target "Get") [name] => do
    let names := (← evaluate dot name).filterMap fun | .text name => some name | _ => none
    return (← evaluate dot target).flatMap fun | .files chart => names.map (.file chart) | _ => []
  | .invoke target arguments => do
    discard <| evaluate dot target
    for argument in arguments do release (← evaluate dot argument)
    return []
  | .call "set" [target, key, value] => do
    let values ← evaluate dot value
    let origins ← evaluate dot target
    let keys := (← evaluate dot key).filterMap fun | .text name => some name | _ => none
    let target : Expression := match target with
      | .group target => target
      | target => target
    let (.variable name, [key]) := (target, keys) | release values; return origins
    unless origins.all (· matches .record _) do release values
    let changed := origins.map (withField key values)
    update name fun _ => changed
    return changed
  | .call function arguments => do apply function (← arguments.mapM (evaluate dot))

partial def apply : String → List Origins → ReadM Origins
  | "include", names :: context => do
    let names := names.filterMap fun | .text name => some name | _ => none
    if names.isEmpty then release (joined context)
    for name in names do
      for body in ((← read).definitions.filter (·.1 == name)).map (·.2) do enter name (joined context) body
    return []
  | "tpl", [templates, context] => do
    release templates
    for template in templates do
      if let .file chart name := template then
        if let some (_, _, source) := (← read).files.find? fun (owner, file, _) => owner == chart && file == name then
          enter s!"{chart}/{name}" context (← (Template.parse source).mapError (s!"{name}: {·}")).nodes
    return []
  | "dict", arguments => do return [.record (← pairs arguments)]
  | "list", arguments | "tuple", arguments => pure (numbered arguments)
  | "index", target :: keys => keys.foldlM selectAny target
  | "get", [target, key] | "hasKey", [target, key] => selectAny target key
  | "dig", arguments => match arguments.reverse with
    | target :: fallback :: keys => return join (← keys.reverse.foldlM selectAny target) fallback
    | _ => return []
  | "pick", target :: keys => return [.record (← keys.flatMapM fun key => do
      let names := key.filterMap fun | .text name => some name | _ => none
      names.mapM fun name => return (name, ← select target name))]
  | "omit", target :: _ | "unset", target :: _ => pure target
  | "first", [target] | "last", [target] => elements target
  | function, arguments => do
    if forwarding.contains function then return joined arguments
    unless tests.contains function do release (joined arguments)
    return []
where
  pairs : List Origins → ReadM (List (String × Origins))
    | [.text key] :: value :: rest => return (key, value) :: (← pairs rest)
    | _ :: value :: rest => do release value; pairs rest
    | _ => pure []

partial def enter (name : String) (context : Origins) (body : List Node) : ReadM Unit := do
  if (← get).visited.contains (name, context) then return
  let variables := (← get).variables
  modify fun s => { s with visited := (name, context) :: s.visited, variables := [("", context)] }
  run context body
  modify fun s => { s with variables }

partial def run (dot : Origins) (body : List Node) : ReadM Unit :=
  for node in body do
    match node with
    | .text _ | .documents _ | .leave _ => pure ()
    | .output value => discard <| evaluate dot value
    | .declare name value => do declare name (← evaluate dot value)
    | .assign name value => do let value ← evaluate dot value; update name (join · value)
    | .block kind names subject body otherwise => within do
      let subject ← evaluate dot subject
      let inner ← if kind == .range then elements subject else pure subject
      match names with
      | [name] => declare name inner
      | [_, name] => declare name inner
      | _ => pure ()
      within (run (if kind == .if then dot else inner) body)
      within (run dot otherwise)

end

partial def embedded : Json → List Parsed
  | .str text => if text.contains "{{" then (Template.parse text).toOption.toList else []
  | .arr items => items.toList.flatMap embedded
  | .obj fields => fields.toList.flatMap (embedded ·.2)
  | _ => []

def shapeOf (package : Package) : Except String Shape := do
  let charts := package.all
  let sources : Sources :=
    { definitions := charts.flatMap fun (_, chart) => chart.definitions.map fun (name, body) => ((name.splitOn "\x00").getLastD "", body)
      files := charts.flatMap fun (path, chart) => chart.files.map fun (name, text) => (path, name, text) }
  let readAll : ReadM Unit := do
    for (path, chart) in charts do
      for condition in chart.conditions do modify fun s => { s with shape := s.shape.adjust id (path.dropLast ++ condition) }
      for tag in chart.tags do modify fun s => { s with shape := s.shape.adjust id ["tags", tag] }
      let bodies := chart.templates.map (·.2) ++ (embedded chart.values).map (·.nodes)
      for (body, index) in bodies.zipIdx do enter s!"{path}#{index}" [.root path] body
  let ((), reading) ← (readAll.run sources).run {}
  return charts.foldl (fun shape (path, chart) => shape.adjust (·.addKeys chart.values) path) reading.shape

end Reader

end Togepi
