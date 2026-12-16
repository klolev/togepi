module

public import Togepi.Chart
public import Togepi.Types

@[expose] public section

open Lean (Json)

namespace Togepi.Placement

open Reader (Mark Use marksIn unknownText alternative)

inductive Step
  | field (name : String)
  | anyField
  | item
  deriving BEq, Repr

inductive Evidence
  | placed (schema : Json)
  | scalar
  | serialized
  | scalars
  | keyed
  deriving BEq

structure Found where
  steps : List Step
  list : Option (List Step) := none
  marks : List Mark
  whole : Bool
  quoted : Bool := false

structure Position where
  stack : List (Nat × Step) := []
  opened : Option Nat := none
  literal : Option Nat := none
  found : List Found := []

def Position.steps (position : Position) : List Step := (position.stack.map (·.2)).reverse

def unquoted (text : String) : String :=
  let text := text.trimAscii.toString
  if text.length ≥ 2 && (text.startsWith "\"" && text.endsWith "\"" || text.startsWith "'" && text.endsWith "'")
  then ((text.drop 1).dropEnd 1).toString else text

def keyAndValue (content : String) : Option (String × String) :=
  match content.splitOn ": " with
  | key :: rest@(_ :: _) => some (key, ": ".intercalate rest)
  | _ => if content.endsWith ":" then some ((content.dropEnd 1).toString, "") else none

def placedMarks (steps : List Step) (text : String) : List Found :=
  (text.splitOn alternative).filterMap fun text =>
    let (marks, around) := marksIn text
    if marks.isEmpty then none else some ⟨steps, none, marks, (unquoted around).isEmpty, !around.trimAscii.isEmpty⟩

partial def Position.read (position : Position) (indent : Nat) (content : String) : Position :=
  if content == "-" || content.startsWith "- " then
    let stack := position.stack.dropWhile fun (depth, step) => depth > indent || (depth == indent && step == .item)
    let rest := (content.drop 1).toString
    let inner := rest.trimAsciiStart.toString
    { position with stack := (indent, .item) :: stack, opened := none }.read (indent + 1 + (rest.length - inner.length)) inner
  else if content.isEmpty then position else
  let choices := content.splitOn alternative
  let (marks, around) := marksIn (choices.headD "")
  let listed := position.opened == some indent || position.stack.any (· == (indent, .item))
  let sibling := position.stack.dropWhile fun (depth, step) => depth > indent || (depth == indent && step == .item)
  let parents := position.stack.dropWhile (·.1 ≥ indent)
  if (unquoted around).isEmpty then
    let list := if listed && sibling.length > parents.length then some (sibling.map (·.2)).reverse else none
    let position := if marks.isEmpty then position else
      { position with stack := parents, opened := none, found := ⟨(parents.map (·.2)).reverse, list, marks, true, !around.trimAscii.isEmpty⟩ :: position.found }
    if choices.length > 1 then position.read indent (alternative.intercalate (choices.drop 1)) else position
  else match keyAndValue content with
  | none => { position with opened := none, found := ⟨position.steps, none, (marksIn content).1, false, false⟩ :: position.found }
  | some (key, value) =>
    let (keyMarks, keyText) := marksIn key
    let step := if keyMarks.isEmpty && !keyText.contains unknownText then Step.field (unquoted keyText) else .anyField
    let keys := keyMarks.filter (·.use == .key)
    let found := if keys.isEmpty then position.found else ⟨(parents.map (·.2)).reverse, none, keys, true, false⟩ :: position.found
    let position := { position with stack := (indent, step) :: parents, found, opened := none }
    let value := ((value.splitOn " #").headD "").trimAscii.toString
    if value.isEmpty then { position with opened := some indent }
    else if value.startsWith "|" || value.startsWith ">" then { position with literal := some indent }
    else { position with found := placedMarks position.steps value ++ position.found }

def Position.line (position : Position) (line : String) : Position :=
  let content := line.trimAscii.toString
  let indent := (line.takeWhile (· == ' ')).toString.length
  if content.isEmpty || content.startsWith "#" then position
  else if position.literal.any (indent > ·) then
    { position with found := ⟨position.steps, none, (marksIn content).1, false, false⟩ :: position.found }
  else { position with literal := none }.read indent content

def child (schemas : Schemas) (schema : Json) (step : Step) : Option Json :=
  let schema := schemas.resolved schema
  let additional := match Codegen.obj? schema "additionalProperties" with
    | some values@(.obj _) => some values
    | _ => none
  match step with
  | .field name => (Codegen.properties schema).lookup name <|> additional
  | .anyField => additional
  | .item => if Codegen.str? schema "type" == some "array" then Codegen.obj? schema "items" else none

def typeAt (schemas : Schemas) (root : Json) (steps : List Step) : Option Json := steps.foldlM (child schemas) root

def isKind (schemas : Schemas) (type : String) (schema : Json) : Bool := Codegen.str? (schemas.resolved schema) "type" == some type

def listOf (items : Json) : Json := Json.mkObj [("type", .str "array"), ("items", items)]

def Found.evidence (schemas : Schemas) (roots : List Json) (found : Found) (mark : Mark) : Option Evidence :=
  let here := roots.findSome? (typeAt schemas · found.steps)
  let list := (found.list.bind fun steps => roots.findSome? (typeAt schemas · steps)).filter (isKind schemas "array")
  let structured (schema : Json) := isKind schemas "array" schema || isKind schemas "object" schema
  match mark.use, found.whole with
  | .key, true => some ((here.filter (isKind schemas "object") |>.map .placed).getD .keyed)
  | .key, false => some .keyed
  | .element, true => some <| match here with
    | some schema =>
      if structured schema || found.quoted && isKind schemas "string" schema then .scalars else .placed (listOf schema)
    | none => .scalars
  | .entry, true => some ((here.map (.placed <| listOf ·)).getD .serialized)
  | .entry, false => some .serialized
  | .element, false => some .scalars
  | .printed, true => some <| match here with
    | some schema => if structured schema || found.quoted && isKind schemas "string" schema then .scalar else .placed schema
    | none => .scalar
  | .serialized, true => some <| match list <|> here with
    | some schema => if isKind schemas "string" schema then .serialized else .placed schema
    | none => .serialized
  | .printed, false => some .scalar
  | .serialized, false => some .serialized

def documents (page : String) : List (List String) :=
  let (current, read) := (page.splitOn "\n").foldl (init := (([] : List String), ([] : List (List String)))) fun (current, read) line =>
    if line.startsWith "---" then ([], current.reverse :: read) else (line :: current, read)
  (current.reverse :: read).reverse

def named (lines : List String) (field : String) (default : List String → Option String) : List String :=
  (lines.filter (·.startsWith s!"{field}:")).flatMap fun line =>
    let (marks, text) := marksIn (line.drop (field.length + 1)).toString
    if marks.isEmpty then [unquoted text] else marks.filterMap (default ·.path)

def ofType (type : String) : Json := Json.mkObj [("type", .str type)]

def rootsOf (schemas : Schemas) (lines : List String) (default : List String → Option String) : List Json :=
  let kinds := named lines "kind" default
  let versions := named lines "apiVersion" default
  let candidates := schemas.kinds.filter fun (gvk, _) => kinds.contains gvk.kind
  let (exact, others) := candidates.partition fun (gvk, _) => versions.contains gvk.apiVersion
  let metadata := Json.mkObj [("$ref", .str "#/definitions/io.k8s.apimachinery.pkg.apis.meta.v1.ObjectMeta")]
  if kinds.isEmpty then [] else
  ((exact ++ others).map (·.2) ++ [ofType "object"]).map fun schema =>
    schema.setObjVal! "properties" (Json.mkObj (("metadata", metadata) :: (Codegen.properties schema).filter (·.1 != "metadata")))

def evidenceIn (schemas : Schemas) (default : List String → Option String) (page : String) : List (List String × Evidence) :=
  (documents page).flatMap fun lines =>
    if !lines.any (·.contains "\x01") then [] else
    let roots := rootsOf schemas lines default
    let position := lines.foldl Position.line {}
    position.found.flatMap fun found => found.marks.filterMap fun mark =>
      (found.evidence schemas roots mark).map (mark.path, ·)

def scalarType (default : Json) : Option String :=
  match default with
  | .bool _ => some "boolean"
  | .num number => some (if Schemas.isInteger number then "integer" else "number")
  | .str _ => some "string"
  | _ => none

def absent (default : Json) : Bool := default == .null || default == .str "" || default == .arr #[] || default == Json.mkObj []

def decide (schemas : Schemas) (default : Json) (evidence : List Evidence) : Option Json :=
  let keyed := evidence.contains .keyed || evidence.any fun
    | .placed schema => isKind schemas "object" schema
    | _ => false
  let placed := (evidence.filterMap fun
    | .placed schema => some (unkeyed (if keyed && !(default matches .arr _) then mapOf schema else schema))
    | _ => none).eraseDups
  let fits := placed.filter fun schema =>
    if absent default || default == .bool false then !(isKind schemas "string" schema && (default matches .arr _ | .obj _))
    else (schemas.mismatches schema default).isEmpty
  let strict := fits.filter (!isIntOrString ·)
  match strict, fits with
  | [schema], _ | [], [schema] => some schema
  | _ :: _ :: _, _ | [], _ :: _ :: _ =>
    match strict.partition fun schema => (Codegen.obj? schema "enum").isSome with
    | ([choices], others) => if others.all (isKind schemas "string") then some choices else (scalarType default).map ofType
    | _ => (scalarType default).map ofType
  | [], [] => match default with
    | .null => if evidence.contains .scalar && !evidence.contains .serialized then some (Json.mkObj [("x-togepi-type", .str "Scalar")]) else none
    | .str "" => if evidence.contains .scalar && !evidence.contains .serialized then some (ofType "string") else none
    | .arr items =>
      let types := (items.toList.map scalarType).eraseDups
      match types with
      | [some type] => some (listOf (ofType type))
      | [] => some (listOf (if evidence.contains .scalars && !evidence.contains .serialized && !keyed then ofType "string" else Json.mkObj []))
      | _ => some (listOf (Json.mkObj []))
    | default => (scalarType default).map ofType
where
  mapOf (schema : Json) : Json :=
    if Codegen.str? schema "type" == some "array" && (Codegen.obj? schema "items").isSome
    then Json.mkObj [("type", .str "object"), ("additionalProperties", schema.getObjValD "items")] else schema
  unkeyed : Json → Json
    | .obj fields => .obj ((fields.erase "x-kubernetes-list-type").erase "x-kubernetes-list-map-keys")
    | schema => schema
  isIntOrString (schema : Json) : Bool := Codegen.str? (schemas.resolved schema) "format" == some "int-or-string"

end Togepi.Placement
