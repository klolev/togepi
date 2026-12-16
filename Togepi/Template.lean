module

public import Lean.Data.Json

@[expose] public section

namespace Togepi.Template

inductive Token
  | identifier (name : String)
  | field (name : String) (attached : Bool)
  | variable (name : String)
  | text (value : String)
  | constant | dot | opening | closing | pipe | comma | declare | assign
  deriving BEq, Repr

inductive Expression
  | dot
  | constant
  | text (value : String)
  | variable (name : String)
  | field (target : Expression) (name : String)
  | call (function : String) (arguments : List Expression)
  | invoke (target : Expression) (arguments : List Expression)
  deriving Inhabited, Repr

inductive Block
  | «if» | «with» | range
  deriving BEq, Repr

inductive Node
  | output (value : Expression)
  | declare (name : String) (value : Expression)
  | assign (name : String) (value : Expression)
  | block (kind : Block) (names : List String) (subject : Expression) (body otherwise : List Node)
  deriving Inhabited, Repr

structure Parsed where
  nodes : List Node := []
  definitions : List (String × List Node) := []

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
  | '-' :: '}' :: '}' :: rest => pure (read.reverse, rest)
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
  | '\'' :: rest => do tokens true (.constant :: read) (← quoted '\'' [] rest).2
  | '$' :: rest =>
    let (name, rest) := rest.span isNameCharacter
    tokens true (.variable (String.ofList name) :: read) rest
  | '.' :: rest =>
    let (name, rest) := rest.span isNameCharacter
    if name.isEmpty then tokens true (.dot :: read) rest
    else tokens true (.field (String.ofList name) attached :: read) rest
  | c :: rest =>
    if c.isWhitespace then tokens false read rest
    else if c.isDigit || c == '-' || c == '+' then
      tokens true (.constant :: read) (rest.dropWhile fun c => isNameCharacter c || c == '.')
    else if isNameCharacter c then
      let (name, rest) := (c :: rest).span isNameCharacter
      tokens true (.identifier (String.ofList name) :: read) rest
    else throw s!"unexpected {c}"
  | [] => throw "unterminated action"

def afterComment : List Char → Except String (List Char)
  | '*' :: '/' :: rest => pure rest
  | _ :: rest => afterComment rest
  | [] => throw "unterminated comment"

partial def actions (read : List (List Token)) : List Char → Except String (List (List Token))
  | '{' :: '{' :: rest => do
    let rest := match rest with
      | '-' :: c :: rest => if c.isWhitespace then rest.dropWhile Char.isWhitespace else '-' :: c :: rest
      | rest => rest
    match rest with
    | '/' :: '*' :: rest => actions read (← tokens false [] (← afterComment rest)).2
    | _ =>
      let (action, rest) ← tokens false [] rest
      actions (action :: read) rest
  | _ :: rest => actions read rest
  | [] => pure read.reverse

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
  | .constant :: rest => found .constant rest
  | .identifier name :: rest => found (if ["true", "false", "nil"].contains name then .constant else .call name []) rest
  | .opening :: rest => do
    let (value, rest) ← pipeline rest
    let .closing :: rest := rest | throw "expected )"
    found value rest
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
  let context ← if action.isEmpty then pure .constant else whole action
  return .output (.call "include" [.text name, context])

abbrev ParseM := StateT (List (String × List Node)) (Except String)

inductive Ending
  | finished | ended | otherwise (action : List Token)

mutual

partial def nodes (read : List Node) : List (List Token) → ParseM (List Node × Ending × List (List Token))
  | [] => pure (read.reverse, .finished, [])
  | action :: rest => match action with
    | [] | [.identifier "break"] | [.identifier "continue"] => nodes read rest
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
  nested (read : List Node) (kind : Block) (action : List Token) (rest : List (List Token)) := do
    let (node, rest) ← block kind action rest
    nodes (node :: read) rest

partial def block (kind : Block) (action : List Token) (rest : List (List Token)) : ParseM (Node × List (List Token)) := do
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
  chained (kind : Block) (action : List Token) (rest : List (List Token)) := do
    let (node, rest) ← block kind action rest
    return ([node], rest)

end

def parse (source : String) : Except String Parsed := do
  let ((body, ending, _), definitions) ← (nodes [] (← actions [] source.toList)).run []
  let .finished := ending | throw "unexpected end or else"
  return ⟨body, definitions⟩

end Togepi.Template
