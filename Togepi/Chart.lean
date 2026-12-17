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
  | key (path : List String)
  | element (path : List String)
  | printed (text : String)
  deriving BEq, Inhabited, Repr

abbrev Origins := List Origin

inductive Use
  | printed | serialized | key | element | entry
  deriving BEq, Repr

structure Mark where
  use : Use
  path : List String
  deriving BEq, Repr

def Mark.text (mark : Mark) : String :=
  let use := match mark.use with | .printed => "p" | .serialized => "s" | .key => "k" | .element => "e" | .entry => "y"
  s!"\x01{"\x02".intercalate (use :: mark.path)}\x01"

def marksIn (text : String) : List Mark × String :=
  let parts := (text.splitOn "\x01").zipIdx
  (parts.filterMap fun (part, index) =>
    if index % 2 == 0 then none else match part.splitOn "\x02" with
      | "p" :: path => some ⟨.printed, path⟩
      | "s" :: path => some ⟨.serialized, path⟩
      | "k" :: path => some ⟨.key, path⟩
      | "e" :: path => some ⟨.element, path⟩
      | "y" :: path => some ⟨.entry, path⟩
      | _ => none,
   String.join (parts.filterMap fun (part, index) => if index % 2 == 0 then some part else none))

def unknownText : String := "\x03"

def alternative : String := "\x04"

def shown (origins : Origins) (use : Use := .printed) : String :=
  let marks := origins.filterMap fun
    | .path path => some (Mark.text ⟨use, path⟩)
    | .key path => some (Mark.text ⟨.key, path⟩)
    | .element path => some (Mark.text ⟨if use == .serialized then .entry else .element, path⟩)
    | .printed text => some text
    | _ => none
  if !marks.isEmpty then String.join marks
  else (origins.findSome? fun | .text text => some text | _ => none).getD unknownText

partial def unprinted (origins : Origins) : Origins :=
  origins.filterMap fun
    | .printed _ => none
    | .record fields => some (.record (fields.map fun (name, value) => (name, unprinted value)))
    | origin => some origin

structure Reading where
  shape : Shape := .empty
  lookedUp : List (List String) := []
  variables : List (String × Origins) := []
  visited : List ((String × Origins) × String) := []
  output : String := ""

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

/-- A value looked up by a computed key can hold any field, unless the chart also reads some by name. -/
def settled (reading : Reading) : Shape :=
  reading.lookedUp.foldl (init := reading.shape) fun shape path =>
    shape.adjust (fun shape => .node (shape.opened || shape.fields.isEmpty) shape.fields) path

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
    for origin in origins do
      match origin with
      | .path path => modify fun s => { s with lookedUp := path :: s.lookedUp }
      | other => release [other]
    return []
  return joined (← names.mapM (select origins))

def elements (origins : Origins) : ReadM Origins := do
  release (origins.filter fun | .record _ => false | _ => true)
  return joined (origins.flatMap fun
    | .record fields => fields.map (·.2)
    | .path path => [[.element path]]
    | _ => [])

def keyOrigins (origins : Origins) : Origins := origins.filterMap fun | .path path => some (.key path) | _ => none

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
  ["default", "coalesce", "or", "required", "deepCopy", "mustDeepCopy", "merge", "mustMerge",
   "mergeOverwrite", "mustMergeOverwrite"]

def serializing : List String :=
  ["toYaml", "toYamlPretty", "mustToYaml", "toJson", "mustToJson", "toRawJson", "mustToRawJson", "toPrettyJson", "mustToPrettyJson"]

def keeping : List String :=
  ["toString", "int", "int64", "float64", "trim", "trimAll", "trimSuffix", "trimPrefix", "trunc", "lower", "upper",
   "replace", "nospace"]

def embedding : List String := ["printf", "print", "println", "b64enc", "sha256sum", "sha1sum", "title", "join", "cat"]

def indented (count : Nat) (text : String) : String :=
  let margin := "".pushn ' ' count
  margin ++ text.replace "\n" ("\n" ++ margin)

def write (text : String) : ReadM Unit := modify fun s => { s with output := s.output ++ text }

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
  | .call "nindent" [count, value] => do return [.printed ("\n" ++ (← moved count value))]
  | .call "indent" [count, value] => do return [.printed (← moved count value)]
  | .call function arguments => do apply function (← arguments.mapM (evaluate dot))
where
  moved (count value : Expression) : ReadM String := do
    let origins ← evaluate dot value
    release origins
    match count with
    | .constant (.integer count) => return indented count.toNat (shown origins)
    | count => release (← evaluate dot count); return unknownText

partial def apply : String → List Origins → ReadM Origins
  | "include", names :: context => do
    let names := names.filterMap fun | .text name => some name | _ => none
    if names.isEmpty then release (joined context)
    let texts ← names.flatMapM fun name => do
      ((← read).definitions.filter (·.1 == name)).mapM fun (_, body) => enter name (joined context) body
    return [.printed (String.join texts)]
  | "tpl", [templates, context] => do
    release templates
    let files ← templates.filterMapM fun template => do
      let .file chart name := template | return none
      let some (_, _, source) := (← read).files.find? fun (owner, file, _) => owner == chart && file == name | return none
      some <$> enter s!"{chart}/{name}" context (← (Template.parse source).mapError (s!"{name}: {·}")).nodes
    return [.printed (if files.isEmpty then shown templates else String.join files)]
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
  | "ternary", [yes, no, _] => return join yes no
  | "and", arguments => return arguments.getLastD []
  | function, arguments => do
    if forwarding.contains function then return joined arguments
    unless tests.contains function do release (joined arguments)
    if serializing.contains function then return [.printed (shown (joined arguments) .serialized)]
    if ["quote", "squote"].contains function then return [.printed s!"\"{shown (joined arguments)}\""]
    if keeping.contains function then return [.printed (shown (arguments.getLastD []))]
    if embedding.contains function then return [.printed (String.join (arguments.map shown) ++ unknownText)]
    return []
where
  pairs : List Origins → ReadM (List (String × Origins))
    | [.text key] :: value :: rest => return (key, value) :: (← pairs rest)
    | _ :: value :: rest => do release value; pairs rest
    | _ => pure []

partial def enter (name : String) (context : Origins) (body : List Node) : ReadM String := do
  let context := unprinted context
  if let some text := (← get).visited.lookup (name, context) then return text
  let { variables, output, .. } ← get
  modify fun s => { s with visited := ((name, context), "") :: s.visited, variables := [("", context)], output := "" }
  run context body
  modifyGet fun s => (s.output, { s with
    variables, output, visited := s.visited.map fun (visit, text) => (visit, if visit == (name, context) then s.output else text) })

partial def run (dot : Origins) (body : List Node) : ReadM Unit :=
  for node in body do
    match node with
    | .documents _ | .leave _ => pure ()
    | .text text => write text
    | .output value => do write (shown (← evaluate dot value))
    | .declare name value => do declare name (← evaluate dot value)
    | .assign name value => do let value ← evaluate dot value; update name (join · value)
    | .block kind names subject body otherwise => within do
      let subject ← evaluate dot subject
      let inner ← if kind == .range then elements subject else pure subject
      match names with
      | [name] => declare name inner
      | [key, name] => do declare key (keyOrigins subject); declare name inner
      | _ => pure ()
      let taken : ReadM String := modifyGet fun s => (s.output, { s with output := "" })
      let before ← taken
      within (run (if kind == .if then dot else inner) body)
      let first ← taken
      unless otherwise.isEmpty do within (run dot otherwise)
      let second ← taken
      let line := (before.takeEndWhile (· != '\n')).toString
      let between := if otherwise.isEmpty then "" else if !first.contains '\n' then alternative
        else "\n" ++ if line.startsWith "---" then "" else line
      write (before ++ first ++ between ++ second)

end

partial def embedded : Json → List Parsed
  | .str text => if text.contains "{{" then (Template.parse text).toOption.toList else []
  | .arr items => items.toList.flatMap embedded
  | .obj fields => fields.toList.flatMap (embedded ·.2)
  | _ => []

structure Read where
  shape : Shape
  pages : List String

def readPackage (package : Package) : Except String Read := do
  let charts := package.all
  let sources : Sources :=
    { definitions := charts.flatMap fun (_, chart) => chart.definitions.map fun (name, body) => ((name.splitOn "\x00").getLastD "", body)
      files := charts.flatMap fun (path, chart) => chart.files.map fun (name, text) => (path, name, text) }
  let readAll : ReadM (List String) := charts.flatMapM fun (path, chart) => do
    for condition in chart.conditions do modify fun s => { s with shape := s.shape.adjust id (path.dropLast ++ condition) }
    for tag in chart.tags do modify fun s => { s with shape := s.shape.adjust id ["tags", tag] }
    let bodies := chart.templates.map (·.2) ++ (embedded chart.values).map (·.nodes)
    bodies.zipIdx.mapM fun (body, index) => enter s!"{path}#{index}" [.root path] body
  let (pages, reading) ← (readAll.run sources).run {}
  return { pages, shape := charts.foldl (fun shape (path, chart) => shape.adjust (·.addKeys chart.values) path) (Reader.settled reading) }

end Reader

end Togepi
