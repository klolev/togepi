module

public import Lean.Data.Json
public import Togepi.Core.Variables
public import L4YAML.Parser.Composition

@[expose] public section

open Lean (Json JsonNumber)
open L4YAML (YamlValue Scalar)

namespace Togepi.Yaml

def digitsValue? (base : Nat) (digits : String) : Option Nat :=
  if digits.isEmpty then none else
  digits.toList.foldlM (init := 0) fun n c =>
    let d := if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10 else base
    if d < base then some (n * base + d) else none

def integer? (text : String) : Option Int :=
  let text := text.replace "_" ""
  let (negative, body) := match text.toList with
    | '-' :: rest => (true, String.ofList rest)
    | '+' :: rest => (false, String.ofList rest)
    | _ => (false, text)
  let value :=
    if body.startsWith "0x" then digitsValue? 16 (body.drop 2).toString
    else if body.startsWith "0o" then digitsValue? 8 (body.drop 2).toString
    else if body.startsWith "0b" then digitsValue? 2 (body.drop 2).toString
    else if body.length > 1 && body.startsWith "0" then digitsValue? 8 (body.drop 1).toString
    else digitsValue? 10 body
  value.map fun n => if negative then -(n : Int) else n

def float? (text : String) : Option Json :=
  let (sign, body) := match text.toList with
    | '-' :: rest => ("-", rest)
    | '+' :: rest => ("", rest)
    | chars => ("", chars)
  let (mantissa, exponent) := body.span (fun c => c != 'e' && c != 'E')
  let (whole, fraction) := mantissa.span Char.isDigit
  let validExponent := match exponent with
    | [] => true
    | _ :: '-' :: digits | _ :: '+' :: digits | _ :: digits => !digits.isEmpty && digits.all Char.isDigit
  let validMantissa := match fraction with
    | [] => !whole.isEmpty
    | '.' :: digits => digits.all Char.isDigit && !(whole.isEmpty && digits.isEmpty)
    | _ => false
  if !(validMantissa && validExponent) then none else
  let whole := match whole.dropWhile (· == '0') with
    | [] => ['0']
    | digits => digits
  let fraction := match fraction with
    | ['.'] | [] => []
    | digits => digits
  match Json.parse (sign ++ String.ofList (whole ++ fraction ++ exponent)) with
  | .ok (.num n) => some (.num n)
  | _ => none

def number? (text : String) : Option Json :=
  (integer? text).map (Json.num ·) <|> float? text

def tagName (tag : String) : String :=
  if tag.startsWith "tag:yaml.org,2002:" then (tag.drop 18).toString
  else if tag.startsWith "!!" then (tag.drop 2).toString
  else tag

def scalarValue (plainAsText : Bool) (s : Scalar) : Json :=
  if plainAsText && s.tag.isNone && s.style == .plain && !["", "~", "null", "Null", "NULL"].contains s.content then .str s.content else
  match s.tag.map tagName with
  | some "str" => .str s.content
  | some "null" => .null
  | some "bool" => .bool (["true", "yes", "y", "on"].contains s.content.toLower)
  | some "int" | some "float" => (number? s.content).getD (.str s.content)
  | _ =>
    if s.style != .plain then .str s.content
    else if ["", "~", "null", "Null", "NULL"].contains s.content then .null
    else if ["true", "True", "TRUE", "yes", "Yes", "YES", "y", "Y", "on", "On", "ON"].contains s.content then .bool true
    else if ["false", "False", "FALSE", "no", "No", "NO", "n", "N", "off", "Off", "OFF"].contains s.content then .bool false
    else (number? s.content).getD (.str s.content)

partial def toJson (plainAsText : Bool) : YamlValue → Except String Json
  | .scalar s => pure (scalarValue plainAsText s)
  | .sequence _ items .. => return .arr (← items.mapM (toJson plainAsText))
  | .mapping _ pairs .. => do
    let fields ← pairs.toList.mapM fun (key, value) => do
      let .scalar key := key | throw "mapping keys must be scalars"
      return (key.content, ← toJson plainAsText value)
    return Json.mkObj fields
  | .alias name => throw s!"unresolved alias *{name}"

def parse (input : String) (plainAsText := false) : Except String (List Json) := do
  let documents ← (L4YAML.TokenParser.parseYaml input).mapError toString
  let values ← documents.toList.mapM (toJson plainAsText ·.value)
  return values.filter (· != .null)

def split (text : String) : List String :=
  let startsDocument (line : String) := line.trimAsciiEnd.toString == "---" || line.startsWith "--- "
  let (finished, last) := (text.splitOn "\n").foldl (init := (([] : List (List String)), ([] : List String))) fun (finished, lines) line =>
    if startsDocument line then (lines :: finished, [line]) else (finished, line :: lines)
  (last :: finished).reverse.map ("\n".intercalate ·.reverse)

/-- Objects without variables as data, the others as text. -/
def template (text : String) : Except String (List Json) := do
  let documents ← (split text).mapM fun document => do
    let objects ← parse document
    return if (placeholders document).isEmpty || objects.isEmpty then objects else [.str document]
  return documents.flatten

def fill (source : String) (values : List (String × String)) : List Json :=
  match Json.parse source with
  | .ok (.arr documents) => documents.toList.map fun
    | .str text => ((parse (substituteVariables text values)).toOption.bind (·.head?)).getD .null
    | document => document
  | _ => []

end Togepi.Yaml
