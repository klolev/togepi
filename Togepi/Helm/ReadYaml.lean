module

public import Togepi.Helm.Value
public import Togepi.Core.YamlParse

@[expose] public section

open Lean (Json)

namespace Togepi.Helm.ReadYaml

structure Line where
  indent : Nat
  text : List Char
  deriving Inhabited

structure Position where
  index : Nat := 0
  line : Option Line

abbrev ReadM := ReaderT (Array Line) (StateT Position (Except String))

def unusual {α : Type} : ReadM α := throw "unusual YAML"

def peek : ReadM (Option Line) := return (← get).line

def advance : ReadM Unit := do
  let lines ← read
  modify fun position => { index := position.index + 1, line := lines[position.index + 1]? }

def replaceLine (line : Line) : ReadM Unit := modify ({ · with line := some line })

def isSpace (c : Char) : Bool := c == ' ' || c == '\t'

def skipSpaces (text : List Char) : List Char := text.dropWhile isSpace

def trimmedEnd (text : List Char) : List Char := (text.reverse.dropWhile isSpace).reverse

def isBlank : List Char → Bool
  | [] => true
  | c :: _ => c == '#'

partial def skipBlank : ReadM Unit := do
  if let some line ← peek then if isBlank line.text then do advance; skipBlank

def ended (rest : List Char) : ReadM Unit := do
  match rest with
  | [] => advance
  | c :: _ => if isSpace c && isBlank (skipSpaces rest) then advance else unusual

def plain (text : String) : Json := Yaml.scalarValue false { content := text, style := .plain }

def keyText (text : String) : String :=
  match plain text with
  | .bool value => toString value
  | .num value => jsonFloat value
  | _ => text

partial def nextText : ReadM (Nat × List Char) := do
  advance
  let some line ← peek | unusual
  if line.text.isEmpty then
    let (blank, text) ← nextText
    return (blank + 1, text)
  return (0, line.text)

def lineBreak (blank : Nat) : List Char := if blank == 0 then [' '] else List.replicate blank '\n'

def escapeLength : Char → Option Nat
  | 'x' => some 2
  | 'u' => some 4
  | 'U' => some 8
  | _ => none

def escaped : Char → Option Char
  | 'n' => some '\n' | 't' => some '\t' | 'r' => some '\r' | '"' => some '"' | '\\' => some '\\' | '/' => some '/' | ' ' => some ' '
  | '0' => some (Char.ofNat 0) | 'a' => some (Char.ofNat 7) | 'b' => some (Char.ofNat 8) | 'v' => some (Char.ofNat 11)
  | 'f' => some (Char.ofNat 12) | 'e' => some (Char.ofNat 27) | 'N' => some (Char.ofNat 0x85) | '_' => some (Char.ofNat 0xa0)
  | 'L' => some (Char.ofNat 0x2028) | 'P' => some (Char.ofNat 0x2029)
  | _ => none

partial def double (read : List Char) : List Char → ReadM (String × List Char)
  | '"' :: rest => return (String.ofList read.reverse, rest)
  | ['\\'] => do
    let (blank, text) ← nextText
    double (List.replicate blank '\n' ++ read) text
  | '\\' :: c :: rest => do
    if let some length := escapeLength c then
      let some code := Yaml.digitsValue? 16 (String.ofList (rest.take length)) | unusual
      if 0xd800 ≤ code && code < 0xe000 then unusual
      return ← double (Char.ofNat code :: read) (rest.drop length)
    let some c := escaped c | unusual
    double (c :: read) rest
  | c :: rest => double (c :: read) rest
  | [] => do
    let (blank, text) ← nextText
    double (lineBreak blank ++ read.dropWhile isSpace) text

partial def single (read : List Char) : List Char → ReadM (String × List Char)
  | '\'' :: '\'' :: rest => single ('\'' :: read) rest
  | '\'' :: rest => return (String.ofList read.reverse, rest)
  | c :: rest => single (c :: read) rest
  | [] => do
    let (blank, text) ← nextText
    single (lineBreak blank ++ read.dropWhile isSpace) text

def special (c : Char) : Bool := "&*!|>%@`,]}?".contains c

def flowMark (c : Char) : Bool := ",[]{}".contains c

partial def flowText (read : List Char) : List Char → List Char × List Char
  | ':' :: rest => if rest.head?.all fun c => isSpace c || flowMark c then (read, ':' :: rest) else flowText (':' :: read) rest
  | '#' :: rest => if read.head?.any isSpace then (read, []) else flowText ('#' :: read) rest
  | c :: rest => if flowMark c then (read, c :: rest) else flowText (c :: read) rest
  | [] => (read, [])

partial def flowNext (text : List Char) : ReadM (List Char) := do
  let text := skipSpaces text
  if isBlank text then do flowNext (← nextText).2 else return text

partial def flowPlain (text : List Char) : ReadM (String × List Char) := do
  let (read, rest) := flowText [] text
  let first := String.ofList (read.dropWhile isSpace).reverse
  if !rest.isEmpty then return (first, rest)
  let next ← flowNext []
  if next.head?.any fun c => flowMark c || c == ':' then return (first, next)
  if next.head?.any fun c => c == '"' || c == '\'' then unusual
  let (more, rest) ← flowPlain next
  return (first ++ " " ++ more, rest)

mutual

partial def flow (text : List Char) : ReadM (Json × List Char) := do
  match ← flowNext text with
  | '[' :: rest => sequence #[] rest
  | '{' :: rest => mapping [] rest
  | '"' :: rest => return (← double [] rest).map Json.str id
  | '\'' :: rest => return (← single [] rest).map Json.str id
  | c :: rest =>
    if special c then unusual
    return (← flowPlain (c :: rest)).map plain id
  | [] => unusual

partial def sequence (items : Array Json) (text : List Char) : ReadM (Json × List Char) := do
  let text ← flowNext text
  if let ']' :: rest := text then return (.arr items, rest)
  let (item, rest) ← flow text
  match ← flowNext rest with
  | ',' :: rest => sequence (items.push item) rest
  | ']' :: rest => return (.arr (items.push item), rest)
  | _ => unusual

partial def mapping (fields : List (String × Json)) (text : List Char) : ReadM (Json × List Char) := do
  let text ← flowNext text
  let (key, rest) ← match text with
    | '}' :: rest => return (Json.mkObj fields.reverse, rest)
    | '"' :: rest => double [] rest
    | '\'' :: rest => single [] rest
    | c :: _ =>
      if special c || flowMark c then unusual
      pure ((← flowPlain text).map keyText id)
    | [] => unusual
  let (value, rest) ← match ← flowNext rest with
    | ':' :: rest => do
      let rest ← flowNext rest
      if rest.head?.any fun c => c == ',' || c == '}' then pure (Json.null, rest) else flow rest
    | rest => pure (Json.null, rest)
  match ← flowNext rest with
  | ',' :: rest => mapping ((key, value) :: fields) rest
  | '}' :: rest => return (Json.mkObj ((key, value) :: fields).reverse, rest)
  | _ => unusual

end

partial def plainText (read : List Char) : List Char → Option (List Char × Bool)
  | ':' :: rest => if rest.head?.all isSpace then none else plainText (':' :: read) rest
  | '#' :: rest => if read.head?.any isSpace then some (read.dropWhile isSpace, true) else plainText ('#' :: read) rest
  | c :: rest => plainText (c :: read) rest
  | [] => some (read.dropWhile isSpace, false)

partial def plainLines (parent : Int) (text : List Char) : ReadM (List Char) := do
  let some (read, commented) := plainText [] text | unusual
  advance
  let rec next (blank : Nat) : ReadM (List Char) := do
    let some line ← peek | return []
    if line.text.isEmpty then do advance; next (blank + 1) else
    if line.indent ≤ parent || line.text.head? == some '#' then return []
    if commented then unusual
    return lineBreak blank ++ (← plainLines parent line.text)
  return read.reverse ++ (← next 0)

inductive Chomp
  | strip | clip | keep

partial def blockLines (indent : Nat) (read : Array (List Char)) : ReadM (Array (List Char)) := do
  let some line ← peek | return read
  if line.indent < indent && !line.text.isEmpty then return read
  advance
  blockLines indent (read.push (List.replicate (line.indent - indent) ' ' ++ line.text))

partial def blockIndent (parent : Int) (index : Nat) : ReadM Nat := do
  let some line := (← read)[index]? | return (parent + 1).toNat
  if line.text.isEmpty then blockIndent parent (index + 1) else return max line.indent (parent + 1).toNat

def folded (lines : List (List Char)) : List Char :=
  go false lines
where
  go (indented : Bool) : List (List Char) → List Char
    | [] => []
    | [line] => line
    | line :: rest@(next :: _) =>
      let nextIndented := next.head?.any isSpace
      if line.isEmpty then '\n' :: go indented rest else
      let current := line.head?.any isSpace
      let blank := next.isEmpty
      let separator := if current || nextIndented then ['\n'] else if blank then
          (if (rest.dropWhile List.isEmpty).head?.any (·.head?.any isSpace) then ['\n'] else [])
        else [' ']
      line ++ separator ++ go current rest

def block (parent : Int) (fold : Bool) (header : List Char) : ReadM Json := do
  let (marks, rest) := header.span fun c => c == '-' || c == '+' || c.isDigit
  unless rest.isEmpty || (rest.head?.any isSpace && isBlank (skipSpaces rest)) do unusual
  let chomp : Chomp := if marks.contains '-' then .strip else if marks.contains '+' then .keep else .clip
  advance
  let indent ← match marks.find? Char.isDigit with
    | some digit => pure ((max parent 0) + (digit.toNat - '0'.toNat)).toNat
    | none => blockIndent parent (← get).index
  let lines := (← blockLines indent #[]).toList
  let trailing := (lines.reverse.takeWhile List.isEmpty).length
  let content := lines.take (lines.length - trailing)
  let text := if fold then folded content else ['\n'].intercalate content
  let ending := match chomp with
    | .strip => []
    | .clip => if content.isEmpty then [] else ['\n']
    | .keep => List.replicate (trailing + if content.isEmpty then 0 else 1) '\n'
  return .str (String.ofList (text ++ ending))

partial def key? (text : List Char) : ReadM (Option (String × List Char)) := do
  let quoted (reader : ReadM (String × List Char)) : ReadM (Option (String × List Char)) := do
    let position ← get
    let (key, rest) ← reader
    if (← get).index != position.index then set position; return none
    match skipSpaces rest with
    | ':' :: rest => if rest.head?.all isSpace then return some (key, rest) else return none
    | _ => return none
  match text with
  | '"' :: rest => quoted (double [] rest)
  | '\'' :: rest => quoted (single [] rest)
  | '[' :: _ | '{' :: _ => return none
  | _ => return bare [] text
where
  bare (read : List Char) : List Char → Option (String × List Char)
    | ':' :: rest =>
      if rest.head?.all isSpace then some (keyText (String.ofList (read.dropWhile isSpace).reverse), rest) else bare (':' :: read) rest
    | '#' :: rest => if read.head?.any isSpace then none else bare ('#' :: read) rest
    | c :: rest => bare (c :: read) rest
    | [] => none

def isItem : List Char → Bool
  | ['-'] => true
  | '-' :: c :: _ => isSpace c
  | _ => false

mutual

partial def inline (parent : Int) (text : List Char) : ReadM Json := do
  match text with
  | '|' :: header => block parent false header
  | '>' :: header => block parent true header
  | '"' :: rest => do
    let (value, rest) ← double [] rest
    ended rest
    return .str value
  | '\'' :: rest => do
    let (value, rest) ← single [] rest
    ended rest
    return .str value
  | '[' :: _ | '{' :: _ => do
    let (value, rest) ← flow text
    ended rest
    return value
  | c :: _ =>
    if special c || isItem text then unusual
    return plain (String.ofList (← plainLines parent text))
  | [] => unusual

partial def node (parent : Int) : ReadM Json := do
  skipBlank
  let some line ← peek | return .null
  if line.indent ≤ parent then return .null
  if isItem line.text then return .arr (← items line.indent #[])
  if line.text.head?.any special then inline parent line.text else
  if (← key? line.text).isSome then return Json.mkObj (← fields line.indent []).reverse
  inline parent line.text

partial def items (indent : Nat) (read : Array Json) : ReadM (Array Json) := do
  skipBlank
  let some line ← peek | return read
  if line.indent < indent || (line.indent == indent && !isItem line.text) then return read
  if line.indent > indent then unusual
  let rest := line.text.drop 1
  let spaces := rest.length - (skipSpaces rest).length
  if isBlank (skipSpaces rest) then advance
  else
    if (rest.take spaces).contains '\t' then unusual
    replaceLine { indent := indent + 1 + spaces, text := skipSpaces rest }
  items indent (read.push (← node indent))

partial def fields (indent : Nat) (read : List (String × Json)) : ReadM (List (String × Json)) := do
  skipBlank
  let some line ← peek | return read
  if line.indent < indent || (line.indent == indent && isItem line.text) then return read
  if line.indent > indent || line.text.head?.any special then unusual
  let some (key, rest) ← key? line.text | unusual
  if key == "<<" then unusual
  let rest := skipSpaces rest
  let value ← if isBlank rest then do
      advance
      skipBlank
      match ← peek with
      | some next => if next.indent == indent && isItem next.text then pure (Json.arr (← items indent #[])) else node indent
      | none => pure .null
    else inline indent rest
  fields indent ((key, value) :: read)

end

def document (text : String) : Except String Json := do
  if text.contains '\r' then throw "unusual YAML"
  let lines ← (text.splitOn "\n").mapM fun line => do
    let characters := line.toList
    let content := characters.dropWhile (· == ' ')
    if content.head? == some '\t' then throw "unusual YAML"
    if line.startsWith "---" || line.startsWith "..." || line.startsWith "%" then throw "unusual YAML"
    return { indent := characters.length - content.length, text := content : Line }
  let lines := (if text.endsWith "\n" then lines.dropLast else lines).toArray
  let reading : ReadM Json := do
    let value ← node (-1)
    skipBlank
    if (← peek).isSome then unusual else return value
  return (← (reading.run lines).run { line := lines[0]? }).1

end Togepi.Helm.ReadYaml

namespace Togepi.Helm

def readYaml (text : String) : Except String Json :=
  match ReadYaml.document text with
  | .ok value => pure value
  | .error _ => return ((← Yaml.parse text).head?).getD .null

end Togepi.Helm
