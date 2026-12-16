module

public import Togepi.Helm.Value

@[expose] public section

open Lean (Json)

namespace Togepi.Helm.Yaml

def digits (text : List Char) : Bool := !text.isEmpty && text.all Char.isDigit

def base60 (text : String) : Bool :=
  let text := match text.toList with
    | '-' :: rest | '+' :: rest => String.ofList rest
    | _ => text
  match text.splitOn ":" with
  | first :: rest@(_ :: _) =>
    first.toList.head?.any Char.isDigit && first.toList.all (fun c => c.isDigit || c == '_')
      && rest.zipIdx.all fun (part, index) =>
        let part := if index + 1 == rest.length then (part.splitOn ".").headD "" else part
        match part.toList with
        | [a] => a.isDigit
        | [a, b] => a.isDigit && a.toNat < '6'.toNat && b.isDigit
        | _ => false
  | _ => false

def timestamp (text : String) : Bool :=
  let characters := text.toList
  let (year, rest) := characters.span Char.isDigit
  if year.length != 4 then false else
  match rest with
  | '-' :: rest =>
    let (month, rest) := rest.span Char.isDigit
    match rest with
    | '-' :: rest =>
      let (day, rest) := rest.span Char.isDigit
      if !(1 ≤ month.length && month.length ≤ 2 && 1 ≤ day.length && day.length ≤ 2) then false else
      match rest with
      | [] => true
      | separator :: rest =>
        if !['T', 't', ' '].contains separator then false else
        match (String.ofList rest).splitOn ":" with
        | hour :: minute :: second :: zone =>
          digits hour.toList && digits minute.toList && second.toList.head?.any Char.isDigit
            && (separator == ' ' && zone.isEmpty && second.toList.all (fun c => c.isDigit || c == '.')
              || separator != ' ' && (second.endsWith "Z" || second.contains '+' || second.contains '-') && zone.length ≤ 1)
        | _ => false
    | _ => false
  | _ => false

def numeric (text : String) : Bool :=
  let plain := (text.replace "_" "").toList
  let unsigned := match plain with
    | '-' :: rest | '+' :: rest => rest
    | rest => rest
  let based (digits : List Char) (valid : Char → Bool) := !digits.isEmpty && digits.all valid
  if text.startsWith "_" then false else
  match unsigned with
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => based rest fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
  | '0' :: 'b' :: rest | '0' :: 'B' :: rest => based rest fun c => c == '0' || c == '1'
  | '0' :: 'o' :: rest | '0' :: 'O' :: rest => based rest fun c => '0' ≤ c && c ≤ '7'
  | _ =>
    let (whole, rest) := unsigned.span Char.isDigit
    let (fraction, rest) := match rest with
      | '.' :: rest => rest.span Char.isDigit
      | rest => ([], rest)
    (!whole.isEmpty || !fraction.isEmpty) && match rest with
      | [] => true
      | e :: rest => (e == 'e' || e == 'E') && digits (match rest with
        | '-' :: rest | '+' :: rest => rest
        | rest => rest)

def reserved : List String :=
  ["", "~", "null", "Null", "NULL", "y", "Y", "yes", "Yes", "YES", "true", "True", "TRUE", "on", "On", "ON",
   "n", "N", "no", "No", "NO", "false", "False", "FALSE", "off", "Off", "OFF", ".nan", ".NaN", ".NAN",
   ".inf", ".Inf", ".INF", "+.inf", "+.Inf", "+.INF", "-.inf", "-.Inf", "-.INF"]

def ambiguous (text : String) : Bool := reserved.contains text || numeric text || timestamp text || base60 text

def isBreak (c : Char) : Bool := c == '\n' || c == '\r' || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029

def printable (c : Char) : Bool :=
  let n := c.toNat
  n == 0x0a || (0x20 ≤ n && n ≤ 0x7e) || (0xa0 ≤ n && n ≤ 0xffff && n != 0xfeff)

structure Analysis where
  blockIndicators : Bool := false
  special : Bool := false
  breaks : Bool := false
  leading : Bool := false
  trailingSpace : Bool := false
  trailing : Bool := false
  breakSpace : Bool := false
  spaceBreak : Bool := false

def analyze (text : List Char) : Analysis := Id.run do
  let mut result : Analysis := { blockIndicators := (String.ofList text).startsWith "---" || (String.ofList text).startsWith "..." }
  let mut previous : Option Char := none
  let mut rest := text
  repeat
    let c :: next := rest | break
    let blankAfter := next.head?.all fun c => c == ' ' || c == '\t' || isBreak c
    let blankBefore := previous.all fun c => c == ' ' || c == '\t' || isBreak c
    let indicator := if previous.isNone then
        ("#,[]{}&*!|>'\"%@`".contains c) || ((c == '?' || c == ':' || c == '-') && blankAfter)
      else (c == ':' && blankAfter) || (c == '#' && blankBefore)
    if indicator then result := { result with blockIndicators := true }
    if !printable c then result := { result with special := true }
    if isBreak c then
      result := { result with breaks := true, leading := result.leading || previous.isNone
                              trailing := result.trailing || next.isEmpty, spaceBreak := result.spaceBreak || previous == some ' ' }
    else if c == ' ' then
      result := { result with leading := result.leading || previous.isNone, trailing := result.trailing || next.isEmpty
                              trailingSpace := result.trailingSpace || next.isEmpty
                              breakSpace := result.breakSpace || previous.any isBreak }
    previous := some c
    rest := next
  return result

def width : Nat := 80

def pad (indent : Nat) : String := "".pushn ' ' indent

partial def folded (indent : Nat) (escape : Char → String) (edges double : Bool) (column : Nat) (text : String) : String :=
  let rec go (out : String) (column : Nat) (first spaced : Bool) : List Char → String
    | [] => out
    | c :: rest =>
      let nextSpace := rest.head? == some ' '
      if c == ' ' && column > width && !spaced && (!edges || (!first && !rest.isEmpty)) && (double || !nextSpace) then
        go (out ++ "\n" ++ pad indent ++ (if double && nextSpace then "\\" else "")) (indent + if double && nextSpace then 1 else 0) false true rest
      else
        let written := escape c
        go (out ++ written) (column + written.length) false (c == ' ') rest
  go "" column true false text.toList

def doubled (c : Char) : String := match c with
  | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
  | c =>
    let n := c.toNat
    if n == 0 then "\\0" else if n == 7 then "\\a" else if n == 8 then "\\b" else if n == 11 then "\\v"
    else if n == 12 then "\\f" else if n == 27 then "\\e" else if n == 0x85 then "\\N" else if n == 0x2028 then "\\L"
    else if n == 0x2029 then "\\P"
    else if printable c && n != 0xfeff then c.toString
    else if n ≤ 0xff then "\\x" ++ hexadecimal n 2 true
    else if n ≤ 0xffff then "\\u" ++ hexadecimal n 4 true
    else "\\U" ++ hexadecimal n 8 true

def literal (indent : Nat) (text : String) : String :=
  let characters := text.toList
  let hint := if characters.head?.any fun c => c == ' ' || isBreak c then "2" else ""
  let chomp := match characters.reverse with
    | last :: previous => if !isBreak last then "-" else if previous.isEmpty || previous.head?.any isBreak then "+" else ""
    | [] => "-"
  let lines := (text.splitOn "\n").map fun line => if line.isEmpty then "" else pad indent ++ line
  "|" ++ hint ++ chomp ++ "\n" ++ "\n".intercalate lines

def scalar (text : String) (indent column : Nat) (key : Bool := false) : String :=
  let analysis := analyze text.toList
  let double := "\"" ++ (if key then String.join (text.toList.map doubled) else folded indent doubled true true (column + 1) text) ++ "\""
  if ambiguous text then double
  else if analysis.breaks && !key then
    if analysis.trailingSpace || analysis.spaceBreak || analysis.special then double else literal indent text
  else if analysis.breaks then double
  else if analysis.leading || analysis.trailing || analysis.blockIndicators || analysis.special then
    if analysis.special then double else
    let escape (c : Char) := if c == '\'' then "''" else c.toString
    "'" ++ (if key then String.join (text.toList.map escape) else folded indent escape true false (column + 1) text) ++ "'"
  else if key then text else folded indent Char.toString false false column text

def before (first second : String) : Bool :=
  go [] first.toList second.toList
where
  number (seed : Nat) (text : List Char) : Nat := text.foldl (fun value c => value * 10 + (c.toNat - '0'.toNat)) seed
  go (read : List Char) : List Char → List Char → Bool
    | [], second => !second.isEmpty
    | _, [] => false
    | a :: first, b :: second =>
      if a == b then go (a :: read) first second else
      let letter (c : Char) := c.isAlpha || c.toNat > 127
      if letter a && letter b then a < b else if letter a || letter b then letter b else
      let seed := if (a == '0' || b == '0') && (read.takeWhile Char.isDigit).any (· != '0') then 1 else 0
      let left := (a :: first).takeWhile Char.isDigit
      let right := (b :: second).takeWhile Char.isDigit
      let (leftValue, rightValue) := (number seed left, number seed right)
      if leftValue != rightValue then leftValue < rightValue
      else if left.length != right.length then left.length < right.length else a < b

def number (value : Lean.JsonNumber) : String :=
  let (digits, point) := digitsOf value
  if digits.length ≤ point && point ≤ 19 then signed value (positional digits point) else printedFloat value

mutual

partial def written (indent column : Nat) : Json → String
  | .null => "null"
  | .bool value => toString value
  | .num value => number value
  | .str value => scalar value (indent + 2) column
  | .arr _ => "[]"
  | .obj _ => "{}"

partial def ended (text : String) : String := if text.endsWith "\n" then text else text ++ "\n"

partial def mapping (indent : Nat) (fields : List (String × Json)) : String :=
  let entries := (fields.mergeSort fun a b => !before b.1 a.1).map fun (key, value) =>
    let key := scalar key indent indent (key := true) ++ ":"
    match value with
    | .obj inner => if inner.isEmpty then key ++ " {}\n" else key ++ "\n" ++ pad (indent + 2) ++ mapping (indent + 2) inner.toList
    | .arr items => if items.isEmpty then key ++ " []\n" else key ++ "\n" ++ pad indent ++ sequence indent items.toList
    | value => ended (key ++ " " ++ written indent (indent + key.length + 1) value)
  (pad indent).intercalate entries

partial def sequence (indent : Nat) (items : List Json) : String :=
  let entries := items.map fun item => match item with
    | .obj inner => if inner.isEmpty then "- {}\n" else "- " ++ mapping (indent + 2) inner.toList
    | .arr inner => if inner.isEmpty then "- []\n" else "- " ++ sequence (indent + 2) inner.toList
    | value => ended ("- " ++ written indent (indent + 2) value)
  (pad indent).intercalate entries

end

def document : Json → String
  | .obj fields => if fields.isEmpty then "{}\n" else mapping 0 fields.toList
  | .arr items => if items.isEmpty then "[]\n" else sequence 0 items.toList
  | value => ended (written 0 0 value)

end Togepi.Helm.Yaml
