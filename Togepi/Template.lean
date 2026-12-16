module

public import Lean.Data.Json

@[expose] public section

open Lean (Json JsonNumber toJson)

namespace Togepi.Template

inductive Constant
  | nothing
  | boolean (value : Bool)
  | integer (value : Int)
  | decimal (value : JsonNumber)
  deriving Inhabited, Repr, BEq

inductive Token
  | identifier (name : String)
  | field (name : String) (attached : Bool)
  | variable (name : String)
  | text (value : String)
  | constant (value : Constant)
  | dot | opening | closing | pipe | comma | declare | assign
  deriving BEq, Repr

inductive Expression
  | dot
  | constant (value : Constant)
  | text (value : String)
  | variable (name : String)
  | field (target : Expression) (name : String)
  | call (function : String) (arguments : List Expression)
  | invoke (target : Expression) (arguments : List Expression)
  | group (value : Expression)
  deriving Inhabited, Repr

inductive Block
  | «if» | «with» | range
  deriving BEq, Repr

inductive Node
  | text (value : String)
  | documents (objects : List Json)
  | leave (next : Bool)
  | output (value : Expression)
  | declare (name : String) (value : Expression)
  | assign (name : String) (value : Expression)
  | block (kind : Block) (names : List String) (subject : Expression) (body otherwise : List Node)
  deriving Inhabited

structure Parsed where
  nodes : List Node := []
  definitions : List (String × List Node) := []

def numeral (text : String) : Except String Constant := do
  let (negative, digits) := if text.startsWith "-" then (true, (text.drop 1).toString)
    else if text.startsWith "+" then (false, (text.drop 1).toString) else (false, text)
  let signed (value : Nat) : Int := if negative then -value else value
  if digits.startsWith "0x" then
    let value := (digits.drop 2).toString.toList.foldl (init := 0) fun value c =>
      value * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)
    return .integer (signed value)
  if let some value := digits.toNat? then return .integer (signed value)
  match Json.parse text with
  | .ok (.num value) => return .decimal value
  | _ => throw s!"bad number {text}"

def isNameCharacter (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat > 127

def unescaped : List Char → List Char
  | '\\' :: 'n' :: rest => '\n' :: unescaped rest
  | '\\' :: 't' :: rest => '\t' :: unescaped rest
  | '\\' :: c :: rest => c :: unescaped rest
  | c :: rest => c :: unescaped rest
  | [] => []

def quoted (quote : Char) : List Char → List Char → Except String (List Char × List Char)
  | read, '\\' :: c :: rest => if quote == '`' then quoted quote ('\\' :: read) (c :: rest) else quoted quote (c :: '\\' :: read) rest
  | read, c :: rest => if c == quote then pure (read.reverse, rest) else quoted quote (c :: read) rest
  | _, [] => throw "unterminated string"
termination_by _ rest => rest.length

partial def tokens (attached : Bool) (read : List Token) : List Char → Except String (List Token × List Char)
  | '}' :: '}' :: rest => pure (read.reverse, rest)
  | '-' :: '}' :: '}' :: rest => pure (read.reverse, rest.dropWhile Char.isWhitespace)
  | ':' :: '=' :: rest => tokens false (.declare :: read) rest
  | '=' :: rest => tokens false (.assign :: read) rest
  | '|' :: rest => tokens false (.pipe :: read) rest
  | ',' :: rest => tokens false (.comma :: read) rest
  | '(' :: rest => tokens false (.opening :: read) rest
  | ')' :: rest => tokens true (.closing :: read) rest
  | '"' :: rest => do
    let (value, rest) ← quoted '"' [] rest
    tokens true (.text (String.ofList (unescaped value)) :: read) rest
  | '`' :: rest => do
    let (value, rest) ← quoted '`' [] rest
    tokens true (.text (String.ofList value) :: read) rest
  | '\'' :: rest => do
    let (value, rest) ← quoted '\'' [] rest
    tokens true (.constant (.integer ((unescaped value).headD ' ').toNat) :: read) rest
  | '$' :: rest =>
    let (name, rest) := rest.span isNameCharacter
    tokens true (.variable (String.ofList name) :: read) rest
  | '.' :: rest =>
    let (name, rest) := rest.span isNameCharacter
    if name.isEmpty then tokens true (.dot :: read) rest
    else tokens true (.field (String.ofList name) attached :: read) rest
  | c :: rest =>
    if c.isWhitespace then tokens false read rest
    else if c.isDigit || c == '-' || c == '+' then do
      let (digits, rest) := rest.span fun c => isNameCharacter c || c == '.'
      let (digits, rest) := match digits.getLast?, rest with
        | some 'e', sign :: rest => if sign == '-' || sign == '+' then
            let (exponent, rest) := rest.span Char.isDigit
            (digits ++ sign :: exponent, rest) else (digits, sign :: rest)
        | _, rest => (digits, rest)
      let value ← numeral (String.ofList (c :: digits))
      tokens true (.constant value :: read) rest
    else if isNameCharacter c then
      let (name, rest) := (c :: rest).span isNameCharacter
      tokens true (.identifier (String.ofList name) :: read) rest
    else throw s!"unexpected {c}"
  | [] => throw "unterminated action"

def afterComment : List Char → Except String (List Char)
  | '*' :: '/' :: rest => pure rest
  | _ :: rest => afterComment rest
  | [] => throw "unterminated comment"

abbrev Item := String ⊕ List Token

partial def items (read : List Item) (text : List Char) : List Char → Except String (List Item)
  | '{' :: '{' :: rest => do
    let (text, rest) := match rest with
      | '-' :: c :: rest => if c.isWhitespace then (text.dropWhile Char.isWhitespace, rest.dropWhile Char.isWhitespace)
          else (text, '-' :: c :: rest)
      | rest => (text, rest)
    let read := if text.isEmpty then read else .inl (String.ofList text.reverse) :: read
    match rest with
    | '/' :: '*' :: rest => items read [] (← tokens false [] (← afterComment rest)).2
    | _ =>
      let (action, rest) ← tokens false [] rest
      items (.inr action :: read) [] rest
  | c :: rest => items read (c :: text) rest
  | [] => pure (if text.isEmpty then read else .inl (String.ofList text.reverse) :: read).reverse

def Expression.piped (value : Expression) : Expression → Expression
  | .call function arguments => .call function (arguments ++ [value])
  | .invoke target arguments => .invoke target (arguments ++ [value])
  | target => .invoke target [value]

def selected (target : Expression) : List Token → Expression × List Token
  | .field name true :: rest => selected (.field target name) rest
  | rest => (target, rest)

mutual

partial def operand : List Token → Except String (Option Expression × List Token)
  | .dot :: rest => found .dot rest
  | .field name _ :: rest => found (.field .dot name) rest
  | .variable name :: rest => found (.variable name) rest
  | .text value :: rest => found (.text value) rest
  | .constant value :: rest => found (.constant value) rest
  | .identifier "true" :: rest => found (.constant (.boolean true)) rest
  | .identifier "false" :: rest => found (.constant (.boolean false)) rest
  | .identifier "nil" :: rest => found (.constant .nothing) rest
  | .identifier name :: rest => found (.call name []) rest
  | .opening :: rest => do
    let (value, rest) ← pipeline rest
    let .closing :: rest := rest | throw "expected )"
    found (.group value) rest
  | rest => pure (none, rest)
where
  found (value : Expression) (rest : List Token) :=
    let (value, rest) := selected value rest
    pure (some value, rest)

partial def operands (read : List Expression) (rest : List Token) : Except String (List Expression × List Token) := do
  match ← operand rest with
  | (some value, rest) => operands (read ++ [value]) rest
  | (none, rest) => pure (read, rest)

partial def command (rest : List Token) : Except String (Expression × List Token) := do
  match ← operands [] rest with
  | ([], _) => throw "expected a value"
  | ([value], rest) => pure (value, rest)
  | (.call function [] :: arguments, rest) => pure (.call function arguments, rest)
  | (target :: arguments, rest) => pure (.invoke target arguments, rest)

partial def pipeline (rest : List Token) : Except String (Expression × List Token) := do
  let (value, rest) ← command rest
  stages value rest
where
  stages (value : Expression) : List Token → Except String (Expression × List Token)
    | .pipe :: rest => do
      let (next, rest) ← command rest
      stages (value.piped next) rest
    | rest => pure (value, rest)

end

def whole (action : List Token) : Except String Expression := do
  let (value, []) ← pipeline action | throw "unexpected text after a value"
  return value

def header : List Token → Except String (List String × Expression)
  | .variable first :: .comma :: .variable second :: .declare :: rest => return ([first, second], ← whole rest)
  | .variable name :: .declare :: rest => return ([name], ← whole rest)
  | action => return ([], ← whole action)

def included (name : String) (action : List Token) : Except String Node := do
  let context ← if action.isEmpty then pure (.constant .nothing) else whole action
  return .output (.call "include" [.text name, context])

abbrev ParseM := StateT (List (String × List Node)) (Except String)

inductive Ending
  | finished | ended | otherwise (action : List Token)

mutual

partial def nodes (read : List Node) : List Item → ParseM (List Node × Ending × List Item)
  | [] => pure (read.reverse, .finished, [])
  | .inl text :: rest => nodes (.text text :: read) rest
  | .inr action :: rest => match action with
    | [] => nodes read rest
    | [.identifier "break"] => nodes (.leave false :: read) rest
    | [.identifier "continue"] => nodes (.leave true :: read) rest
    | [.identifier "end"] => pure (read.reverse, .ended, rest)
    | .identifier "else" :: action => pure (read.reverse, .otherwise action, rest)
    | .identifier "if" :: action => nested read .if action rest
    | .identifier "with" :: action => nested read .with action rest
    | .identifier "range" :: action => nested read .range action rest
    | [.identifier "define", .text name] => do
      let (body, .ended, rest) ← nodes [] rest | throw s!"{name} has no end"
      modify ((name, body) :: ·)
      nodes read rest
    | .identifier "block" :: .text name :: action => do
      let (body, .ended, rest) ← nodes [] rest | throw s!"{name} has no end"
      modify ((name, body) :: ·)
      nodes ((← included name action) :: read) rest
    | .identifier "template" :: .text name :: action => do nodes ((← included name action) :: read) rest
    | .variable name :: .declare :: action => do nodes (.declare name (← whole action) :: read) rest
    | .variable name :: .assign :: action => do nodes (.assign name (← whole action) :: read) rest
    | action => do nodes (.output (← whole action) :: read) rest
where
  nested (read : List Node) (kind : Block) (action : List Token) (rest : List Item) := do
    let (node, rest) ← block kind action rest
    nodes (node :: read) rest

partial def block (kind : Block) (action : List Token) (rest : List Item) : ParseM (Node × List Item) := do
  let (names, subject) ← header action
  let (body, ending, rest) ← nodes [] rest
  let (otherwise, rest) ← match ending with
    | .ended => pure ([], rest)
    | .otherwise (.identifier "if" :: action) => chained .if action rest
    | .otherwise (.identifier "with" :: action) => chained .with action rest
    | .otherwise [] => do
      let (body, .ended, rest) ← nodes [] rest | throw "else has no end"
      pure (body, rest)
    | .otherwise _ => throw "unexpected text after else"
    | .finished => throw "a block has no end"
  return (.block kind names subject body otherwise, rest)
where
  chained (kind : Block) (action : List Token) (rest : List Item) := do
    let (node, rest) ← block kind action rest
    return ([node], rest)

end

def parse (source : String) : Except String Parsed := do
  let ((body, ending, _), definitions) ← (nodes [] (← items [] [] source.toList)).run []
  let .finished := ending | throw "unexpected end or else"
  return ⟨body, definitions⟩

partial def Expression.toJson : Expression → Json
  | .dot => .num 0
  | .constant .nothing => .null
  | .constant (.boolean value) => .bool value
  | .constant (.integer value) => .arr #[.str "i", .num value]
  | .constant (.decimal value) => .arr #[.str "d", .num value]
  | .text value => .str value
  | .variable name => .arr #[.str "$", .str name]
  | .field target name => .arr #[.str ".", target.toJson, .str name]
  | .call function arguments => .arr (#[.str "c", .str function] ++ (arguments.map toJson).toArray)
  | .group value => .arr #[.str "g", value.toJson]
  | .invoke target arguments => .arr (#[.str "m", target.toJson] ++ (arguments.map toJson).toArray)

partial def Expression.ofJson : Json → Except String Expression
  | .null => pure (.constant .nothing)
  | .bool value => pure (.constant (.boolean value))
  | .str value => pure (.text value)
  | .arr items => match items.toList with
    | [.str "i", .num value] => pure (.constant (.integer value.mantissa))
    | [.str "d", .num value] => pure (.constant (.decimal value))
    | [.str "$", .str name] => pure (.variable name)
    | [.str ".", target, .str name] => return .field (← ofJson target) name
    | [.str "g", value] => return .group (← ofJson value)
    | .str "c" :: .str function :: arguments => return .call function (← arguments.mapM ofJson)
    | .str "m" :: target :: arguments => return .invoke (← ofJson target) (← arguments.mapM ofJson)
    | _ => throw "bad template data"
  | _ => pure .dot

partial def Node.toJson : Node → Json
  | .text value => .str value
  | .documents objects => .arr (#[.str "objects"] ++ objects.toArray)
  | .leave next => .bool next
  | .output value => .arr #[.str "output", value.toJson]
  | .declare name value => .arr #[.str "declare", .str name, value.toJson]
  | .assign name value => .arr #[.str "assign", .str name, value.toJson]
  | .block kind names subject body otherwise => .arr #[.str (match kind with | .if => "if" | .with => "with" | .range => "range"),
      Lean.toJson names, subject.toJson, .arr (body.map toJson).toArray, .arr (otherwise.map toJson).toArray]

partial def Node.ofJson : Json → Except String Node
  | .str value => pure (.text value)
  | .bool next => pure (.leave next)
  | .arr items => match items.toList with
    | .str "objects" :: objects => pure (.documents objects)
    | [.str "output", value] => return .output (← Expression.ofJson value)
    | [.str "declare", .str name, value] => return .declare name (← Expression.ofJson value)
    | [.str "assign", .str name, value] => return .assign name (← Expression.ofJson value)
    | [.str kind, .arr names, subject, .arr body, .arr otherwise] => do
      let kind := match kind with | "if" => Block.if | "with" => .with | _ => .range
      return .block kind (names.toList.filterMap (·.getStr?.toOption)) (← Expression.ofJson subject)
        (← body.toList.mapM ofJson) (← otherwise.toList.mapM ofJson)
    | _ => throw "bad template data"
  | _ => throw "bad template data"

end Togepi.Template
