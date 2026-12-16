module

public import Togepi.Helm.Value
public import Togepi.Core.Base64
public import Togepi.Semver
public import Regex

@[expose] public section

open Lean (Json JsonNumber)

namespace Togepi.Helm

def rounds : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotateRight (value : UInt32) (count : UInt32) : UInt32 := (value >>> count) ||| (value <<< (32 - count))

def rotateLeft (value : UInt32) (count : UInt32) : UInt32 := (value <<< count) ||| (value >>> (32 - count))

def blocks (bytes : ByteArray) : Array (Array UInt32) := Id.run do
  let length := bytes.size
  let mut padded := bytes.push 0x80
  while padded.size % 64 != 56 do padded := padded.push 0
  for index in [0:8] do padded := padded.push ((length * 8) >>> (8 * (7 - index))).toUInt8
  let mut result := #[]
  for start in [0:padded.size / 64] do
    let mut words := #[]
    for index in [0:16] do
      let byte (offset : Nat) : UInt32 := (padded.get! (start * 64 + index * 4 + offset)).toUInt32
      words := words.push ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
    result := result.push words
  return result

def digest (words : Array UInt32) : String := String.join (words.toList.map fun word => hexadecimal word.toNat 8)

def sha256 (text : String) : String := Id.run do
  let mut state : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for block in blocks text.toUTF8 do
    let mut words := block
    for index in [16:64] do
      let a := words[index - 15]!
      let b := words[index - 2]!
      let first := rotateRight a 7 ^^^ rotateRight a 18 ^^^ (a >>> 3)
      let second := rotateRight b 17 ^^^ rotateRight b 19 ^^^ (b >>> 10)
      words := words.push (words[index - 16]! + first + words[index - 7]! + second)
    let mut s := state
    for index in [0:64] do
      let e := s[4]!
      let a := s[0]!
      let mixed := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
      let first := s[7]! + mixed + ((e &&& s[5]!) ^^^ (~~~e &&& s[6]!)) + rounds[index]! + words[index]!
      let second := (rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22)
        + ((a &&& s[1]!) ^^^ (a &&& s[2]!) ^^^ (s[1]! &&& s[2]!))
      s := #[first + second, a, s[1]!, s[2]!, s[3]! + first, e, s[5]!, s[6]!]
    state := state.zipWith (· + ·) s
  return digest state

def sha1 (text : String) : String := Id.run do
  let mut state : Array UInt32 := #[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]
  for block in blocks text.toUTF8 do
    let mut words := block
    for index in [16:80] do
      words := words.push (rotateLeft (words[index - 3]! ^^^ words[index - 8]! ^^^ words[index - 14]! ^^^ words[index - 16]!) 1)
    let mut s := state
    for index in [0:80] do
      let (b, c, d) := (s[1]!, s[2]!, s[3]!)
      let (mixed, constant) : UInt32 × UInt32 :=
        if index < 20 then ((b &&& c) ||| (~~~b &&& d), 0x5a827999)
        else if index < 40 then (b ^^^ c ^^^ d, 0x6ed9eba1)
        else if index < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8f1bbcdc)
        else (b ^^^ c ^^^ d, 0xca62c1d6)
      s := #[rotateLeft s[0]! 5 + mixed + s[4]! + constant + words[index]!, s[0]!, rotateLeft b 30, c, d]
    state := state.zipWith (· + ·) s
  return digest state

def semver (text : String) : Except String SemVer :=
  let bare := withoutV text
  let separator := bare.toList.find? fun c => c == '-' || c == '+'
  let core := (separator.map fun c => (bare.splitOn c.toString).headD "").getD bare
  let padded := core ++ String.join (List.replicate (3 - (core.splitOn ".").length) ".0") ++ (bare.drop core.length).toString
  match SemVer.parse? padded with
  | some version => pure version
  | none => throw s!"invalid semantic version {text}"

def satisfies (constraint version : String) : Except String Bool := do
  let word (text : String) : String :=
    match text.splitOn "-" with
    | core :: rest@(_ :: _) => core ++ String.join (List.replicate (3 - (core.splitOn ".").length) ".0") ++ "-" ++ "-".intercalate rest
    | _ => text
  let words := (constraint.replace "," " ").splitOn " " |>.filter (!·.isEmpty)
  let rec hyphened : List String → List String
    | low :: "-" :: high :: rest => s!">={low}" :: s!"<={high}" :: hyphened rest
    | text :: rest => word text :: hyphened rest
    | [] => []
  let text := " ".intercalate (hyphened words) |>.replace "=>" ">=" |>.replace "=<" "<=" |>.replace "~>" "~"
  let some parsed := Constraint.parse? text | throw s!"improper constraint: {constraint}"
  return parsed.matches (← semver version)

def literalDashes : List Char → List Char
  | '\\' :: kind :: '-' :: next :: rest =>
    if ['w', 'd', 's'].contains kind && next != ']' then '\\' :: kind :: '\\' :: '-' :: literalDashes (next :: rest)
    else '\\' :: kind :: literalDashes ('-' :: next :: rest)
  | '\\' :: c :: rest => '\\' :: c :: literalDashes rest
  | c :: rest => c :: literalDashes rest
  | [] => []

def compiled (pattern : String) : Except String Regex :=
  (Regex.parse (String.ofList (literalDashes pattern.toList))).mapError fun _ => s!"togepi can't read the regular expression {pattern}"

def matchesText (pattern text : String) : Except String Bool := do
  if pattern.startsWith "(?m)" then
    let regex ← compiled (pattern.drop 4).toString
    return (text.splitOn "\n").any regex.test
  return (← compiled pattern).test text

def expanded {haystack : String} (template : String) (groups : Regex.CapturedGroups haystack) : String :=
  go template.toList
where
  group (name : String) : String := match name.toNat? with
    | some index => ((groups.get index).map (·.toString)).getD ""
    | none => ""
  go : List Char → String
    | '$' :: '$' :: rest => "$" ++ go rest
    | '$' :: '{' :: rest =>
      let name := rest.takeWhile (· != '}')
      group (String.ofList name) ++ go (rest.drop (name.length + 1))
    | '$' :: rest =>
      let name := rest.takeWhile fun c => c.isAlphanum || c == '_'
      if name.isEmpty then "$" ++ go rest else group (String.ofList name) ++ go (rest.drop name.length)
    | c :: rest => c.toString ++ go rest
    | [] => ""
  termination_by characters => characters.length
  decreasing_by all_goals simp_all; try omega

def quotedPattern (text : String) : String :=
  String.join (text.toList.map fun c => if "\\.+*?()|[]{}^$".contains c then "\\" ++ c.toString else c.toString)

partial def globbed : List Char → List Char → Bool
  | '*' :: '*' :: rest, text => globbed rest text || (match text with | _ :: text => globbed ('*' :: '*' :: rest) text | [] => false)
  | '*' :: rest, text => globbed rest text || (match text with | c :: text => c != '/' && globbed ('*' :: rest) text | [] => false)
  | '?' :: rest, c :: text => c != '/' && globbed rest text
  | '{' :: rest, text =>
    let choices := rest.takeWhile (· != '}')
    let after := rest.drop (choices.length + 1)
    ((String.ofList choices).splitOn ",").any fun choice => globbed (choice.toList ++ after) text
  | a :: rest, b :: text => a == b && globbed rest text
  | [], text => text.isEmpty
  | _, [] => false

def titled (text : String) : String :=
  let rec go (previous : Char) : List Char → List Char
    | c :: rest => (if previous.isAlphanum || previous == '_' || previous == '\'' then c else c.toUpper) :: go c rest
    | [] => []
  String.ofList (go ' ' text.toList)

def cleaned (path : String) : String :=
  let rooted := path.startsWith "/"
  let parts := (path.splitOn "/").foldl (init := []) fun (kept : List String) part =>
    if part.isEmpty || part == "." then kept else
    if part == ".." then match kept with
      | last :: rest => if last == ".." then part :: kept else rest
      | [] => if rooted then [] else [part]
    else part :: kept
  let joined := "/".intercalate parts.reverse
  if rooted then "/" ++ joined else if joined.isEmpty then "." else joined

def baseName (path : String) : String :=
  match ((path.splitOn "/").filter (!·.isEmpty)).getLast? with
  | some name => name
  | none => if path.isEmpty then "." else "/"

def directoryName (path : String) : String :=
  cleaned (path.take (path.length - ((path.splitOn "/").getLast?.getD "").length)).toString

def extension (path : String) : String :=
  match ((path.splitOn "/").getLast?.getD "").splitOn "." with
  | _ :: rest@(_ :: _) => "." ++ rest.getLast?.getD ""
  | _ => ""

def decimal (value : JsonNumber) (places : Nat) : String :=
  let scaled := value.mantissa.natAbs * 10 ^ places
  let unit := 10 ^ value.exponent
  let quotient := scaled / unit
  let remainder := scaled % unit
  let rounded := if remainder * 2 > unit || (remainder * 2 == unit && quotient % 2 == 1) then quotient + 1 else quotient
  let digits := toString rounded
  let digits := zeros (places + 1 - digits.length) ++ digits
  let whole := (digits.take (digits.length - places)).toString
  signed value (if places == 0 then whole else whole ++ "." ++ (digits.drop (digits.length - places)).toString)

structure Verb where
  minus : Bool := false
  plus : Bool := false
  zero : Bool := false
  space : Bool := false
  sharp : Bool := false
  width : Nat := 0
  precision : Option Nat := none

def Verb.padded (verb : Verb) (text : String) (numeric : Bool := false) : String :=
  let missing := verb.width - text.length
  if verb.minus then text ++ "".pushn ' ' missing
  else if verb.zero && numeric then
    if text.startsWith "-" || text.startsWith "+" then (text.take 1).toString ++ zeros missing ++ (text.drop 1).toString else zeros missing ++ text
  else "".pushn ' ' missing ++ text

partial def formatted (verb : Verb) (letter : Char) (value : Value) : RenderM String := do
  let wrong : RenderM String := do
    if value matches .null then return s!"%!{letter}(<nil>)"
    return s!"%!{letter}({value.type}={← printed value})"
  let number (value : Int) (text : Nat → String) :=
    verb.padded ((if value < 0 then "-" else if verb.plus then "+" else if verb.space then " " else "") ++ text value.natAbs) true
  let floating (value : JsonNumber) (text : String) := verb.padded ((if verb.plus && value.mantissa ≥ 0 then "+" else "") ++ text) true
  match letter, value with
  | 'T', value => return verb.padded value.type
  | 'v', .null => return verb.padded "<nil>"
  | 'v', .integer value => return number value toString
  | 'v', .float value => return floating value (printedFloat value)
  | 'v', value => return verb.padded (← printed value)
  | 'd', .integer value => return number value toString
  | 'x', .integer value => return number value (hexadecimal · 0)
  | 'X', .integer value => return number value (hexadecimal · 0 true)
  | 'o', .integer value => return number value fun value => String.ofList (Nat.toDigits 8 value)
  | 'b', .integer value => return number value fun value => String.ofList (Nat.toDigits 2 value)
  | 'c', .integer value => return verb.padded (Char.ofNat value.toNat).toString
  | 'U', .integer value => return verb.padded ("U+" ++ hexadecimal value.toNat 4 true)
  | 'f', .float value | 'F', .float value => return floating value (decimal value (verb.precision.getD 6))
  | 'g', .float value => return floating value (printedFloat value)
  | 'e', .float value =>
    let (digits, point) := digitsOf value
    let places := verb.precision.getD 6
    let rounded := decimal ⟨digits.toNat!, digits.length - 1⟩ places
    return floating value (signed value (rounded ++ ((scientific "1" point 2).drop 1).toString))
  | 't', .bool value => return verb.padded (toString value)
  | 's', .text text => return verb.padded ((verb.precision.map fun count => (text.take count).toString).getD text)
  | 'q', .text text => return verb.padded (quotedText text)
  | 'x', .text text => return verb.padded (String.join (text.toUTF8.toList.map fun byte => hexadecimal byte.toNat 2))
  | 's', .list items | 'q', .list items | 'd', .list items =>
    return "[" ++ " ".intercalate (← items.toList.mapM (formatted verb letter)) ++ "]"
  | 's', .map reference => do
    let fields ← (← fieldsOf reference).toList.mapM fun (key, value) => return s!"{key}:{← formatted verb letter value}"
    return "map[" ++ " ".intercalate fields ++ "]"
  | _, _ => wrong

partial def format (template : String) (arguments : List Value) : RenderM String :=
  go "" template.toList arguments false
where
  flags (verb : Verb) : List Char → Verb × List Char
    | '-' :: rest => flags { verb with minus := true } rest
    | '+' :: rest => flags { verb with plus := true } rest
    | '0' :: rest => flags { verb with zero := true } rest
    | ' ' :: rest => flags { verb with space := true } rest
    | '#' :: rest => flags { verb with sharp := true } rest
    | rest => (verb, rest)
  go (out : String) : List Char → List Value → Bool → RenderM String
    | '%' :: '%' :: rest, arguments, used => go (out.push '%') rest arguments used
    | '%' :: rest, arguments, _ => do
      let (verb, rest) := flags {} rest
      let (width, rest) := rest.span Char.isDigit
      let verb := { verb with width := (String.ofList width).toNat?.getD 0 }
      let (verb, rest) := match rest with
        | '.' :: rest =>
          let (precision, rest) := rest.span Char.isDigit
          ({ verb with precision := some ((String.ofList precision).toNat?.getD 0) }, rest)
        | rest => (verb, rest)
      let letter :: rest := rest | return out ++ "%!(NOVERB)"
      let value :: arguments := arguments | go (out ++ s!"%!{letter}(MISSING)") rest [] true
      go (out ++ (← formatted verb letter value)) rest arguments true
    | c :: rest, arguments, used => go (out.push c) rest arguments used
    | [], [], _ => return out
    | [], extra, _ => do
      let described ← extra.mapM fun value => do
        if value matches .null then return "<nil>" else return s!"{value.type}={← printed value}"
      return out ++ "%!(EXTRA " ++ ", ".intercalate described ++ ")"

end Togepi.Helm
