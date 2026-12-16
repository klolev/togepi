module

public import Lean.Data.Json
public import Std.Data.TreeMap
public import Togepi.Template
public import Togepi.Core.Object
public import Togepi.Core.Question

@[expose] public section

open Lean (Json JsonNumber)

namespace Togepi.Helm

inductive Value
  | null
  | bool (value : Bool)
  | integer (value : Int)
  | float (value : JsonNumber)
  | text (value : String)
  | list (items : Array Value)
  | map (reference : Nat)
  | files (entries : List (String × String))
  | apis
  deriving Inhabited

abbrev Fields := Std.TreeMap String Value

structure Environment where
  definitions : Std.HashMap String (List Template.Node)
  apiVersions : List String := []
  answers : Option (Array Json) := none

structure State where
  heap : Array Fields := #[]
  variables : List (String × Value) := []
  output : String := ""
  objects : Array Json := #[]
  depth : Nat := 0
  asked : Nat := 0

abbrev RenderM := ReaderT Environment (StateT State (Except Stop))

def ask (question : Question) : RenderM Json := do
  let asked ← modifyGet fun s => (s.asked, { s with asked := s.asked + 1 })
  match ((← read).answers.getD #[])[asked]? with
  | some answer => return answer
  | none => throwThe Stop (.asks question)

def allocate (fields : Fields) : RenderM Value :=
  modifyGet fun s => (.map s.heap.size, { s with heap := s.heap.push fields })

def fieldsOf (reference : Nat) : RenderM Fields := return (← get).heap.getD reference {}

def updateFields (reference : Nat) (change : Fields → Fields) : RenderM Unit :=
  modify fun s => { s with heap := s.heap.modify reference change }

partial def ofJson : Json → RenderM Value
  | .null => pure .null
  | .bool value => pure (.bool value)
  | .num value => pure (.float value)
  | .str value => pure (.text value)
  | .arr items => return .list (← items.mapM ofJson)
  | .obj fields => do
    let mut map : Fields := {}
    for (key, value) in fields.toList do map := map.insert key (← ofJson value)
    allocate map

partial def toJson : Value → RenderM Json
  | .null | .apis => pure .null
  | .bool value => pure (.bool value)
  | .integer value => pure (.num value)
  | .float value => pure (.num value)
  | .text value => pure (.str value)
  | .list items => return .arr (← items.mapM toJson)
  | .files entries => return Json.mkObj (entries.map fun (name, text) => (name, .str text))
  | .map reference => do
    return Json.mkObj (← (← fieldsOf reference).toList.mapM fun (key, value) => return (key, ← toJson value))

partial def equal (first second : Value) : RenderM Bool := do
  return (← toJson first) == (← toJson second)

partial def copied : Value → RenderM Value
  | .list items => return .list (← items.mapM copied)
  | .map reference => do
    let mut map : Fields := {}
    for (key, value) in (← fieldsOf reference).toList do map := map.insert key (← copied value)
    allocate map
  | value => pure value

def isEmpty : Value → RenderM Bool
  | .null => pure true
  | .bool value => pure !value
  | .integer value => pure (value == 0)
  | .float value => pure (value.mantissa == 0)
  | .text value => pure value.isEmpty
  | .list items => pure items.isEmpty
  | .map reference => return (← fieldsOf reference).isEmpty
  | .files _ | .apis => pure false

def digitsOf (value : JsonNumber) : String × Int :=
  let digits := toString value.mantissa.natAbs
  let trimmed := String.ofList (digits.toList.reverse.dropWhile (· == '0')).reverse
  (if trimmed.isEmpty then "0" else trimmed, if trimmed.isEmpty then 1 else digits.length - (value.exponent : Int))

def zeros (count : Nat) : String := "".pushn '0' count

def positional (digits : String) (point : Int) : String :=
  if point ≤ 0 then "0." ++ zeros (-point).toNat ++ digits
  else if digits.length ≤ point then digits ++ zeros (point.toNat - digits.length)
  else (digits.take point.toNat).toString ++ "." ++ (digits.drop point.toNat).toString

def scientific (digits : String) (point : Int) (width : Nat) : String :=
  let exponent := point - 1
  let power := toString exponent.natAbs
  (digits.take 1).toString ++ (if digits.length > 1 then "." ++ (digits.drop 1).toString else "")
    ++ "e" ++ (if exponent < 0 then "-" else "+") ++ zeros (width - power.length) ++ power

def signed (value : JsonNumber) (text : String) : String := if value.mantissa < 0 then "-" ++ text else text

def printedFloat (value : JsonNumber) : String :=
  let (digits, point) := digitsOf value
  signed value (if point - 1 < -4 || point - 1 ≥ 21 || (point - 1 ≥ 6 && digits != "0")
    then scientific digits point 2 else positional digits point)

def jsonFloat (value : JsonNumber) : String :=
  let (digits, point) := digitsOf value
  signed value (if digits != "0" && (point - 1 < -6 || point - 1 ≥ 21) then scientific digits point 1 else positional digits point)

def truncated (value : JsonNumber) : Int := value.mantissa.tdiv (10 ^ value.exponent : Nat)

partial def printed : Value → RenderM String
  | .null => pure "<nil>"
  | .bool value => pure (toString value)
  | .integer value => pure (toString value)
  | .float value => pure (printedFloat value)
  | .text value => pure value
  | .list items => return "[" ++ " ".intercalate (← items.toList.mapM printed) ++ "]"
  | .map reference => do
    let fields ← (← fieldsOf reference).toList.mapM fun (key, value) => return s!"{key}:{← printed value}"
    return "map[" ++ " ".intercalate fields ++ "]"
  | .files _ => pure "map[]"
  | .apis => return "[" ++ " ".intercalate (← read).apiVersions ++ "]"

def Value.type : Value → String
  | .null => "<nil>"
  | .bool _ => "bool"
  | .integer _ => "int"
  | .float _ => "float64"
  | .text _ => "string"
  | .list _ => "[]interface {}"
  | .map _ => "map[string]interface {}"
  | .files _ => "engine.files"
  | .apis => "common.VersionSet"

def Value.kind : Value → String
  | .null => "invalid"
  | .list _ | .apis => "slice"
  | .map _ | .files _ => "map"
  | value => value.type

def hexadecimal (value width : Nat) (upper := false) : String :=
  let digits := String.ofList (Nat.toDigits 16 value)
  zeros (width - digits.length) ++ if upper then digits.toUpper else digits

def hidden (c : Char) : Bool :=
  let n := c.toNat
  (0x7f ≤ n && n ≤ 0xa0) || n == 0xad || (0x200b ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202e) || n == 0xfeff
    || (0xe000 ≤ n && n ≤ 0xf8ff)

def quotedText (text : String) : String :=
  let escape (c : Char) : String := match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
    | c =>
      let n := c.toNat
      if n == 7 then "\\a" else if n == 8 then "\\b" else if n == 12 then "\\f" else if n == 11 then "\\v"
      else if n < 0x20 || n == 0x7f then "\\x" ++ hexadecimal n 2
      else if hidden c then "\\u" ++ hexadecimal n 4 else c.toString
  "\"" ++ String.join (text.toList.map escape) ++ "\""

def jsonText (escapeHtml : Bool) (text : String) : String :=
  let escape (c : Char) : String := match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
    | c =>
      let n := c.toNat
      if n == 8 then "\\b" else if n == 12 then "\\f"
      else if n < 0x20 || n == 0x2028 || n == 0x2029 || (escapeHtml && (c == '<' || c == '>' || c == '&')) then "\\u" ++ hexadecimal n 4
      else c.toString
  "\"" ++ String.join (text.toList.map escape) ++ "\""

partial def json (escapeHtml : Bool) : Json → String
  | .null => "null"
  | .bool value => toString value
  | .num value => jsonFloat value
  | .str value => jsonText escapeHtml value
  | .arr items => "[" ++ ",".intercalate (items.toList.map (json escapeHtml)) ++ "]"
  | .obj fields => "{" ++ ",".intercalate (fields.toList.map fun (key, value) =>
      jsonText escapeHtml key ++ ":" ++ json escapeHtml value) ++ "}"

partial def prettyJson (indent : String) : Json → String
  | .arr items =>
    if items.isEmpty then "[]" else
    let inner := indent ++ "  "
    "[\n" ++ ",\n".intercalate (items.toList.map (inner ++ prettyJson inner ·)) ++ "\n" ++ indent ++ "]"
  | .obj fields =>
    if fields.isEmpty then "{}" else
    let inner := indent ++ "  "
    "{\n" ++ ",\n".intercalate (fields.toList.map fun (key, value) =>
      inner ++ jsonText true key ++ ": " ++ prettyJson inner value) ++ "\n" ++ indent ++ "}"
  | value => json true value

end Togepi.Helm
