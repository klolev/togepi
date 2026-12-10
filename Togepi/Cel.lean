module

@[expose] public section

namespace Togepi.Cel

inductive Expr where
  | ident (name : String)
  | int (value : Int)
  | string (value : String)
  | bool (value : Bool)
  | list (elements : List Expr)
  | select (target : Expr) (field : String)
  | call (target : Option Expr) (function : String) (arguments : List Expr)
  | index (target key : Expr)
  | unary (operator : String) (operand : Expr)
  | binary (operator : String) (left right : Expr)
  | conditional (test yes no : Expr)
  deriving Inhabited, Repr

inductive Token where
  | ident (name : String)
  | int (value : Nat)
  | string (value : String)
  | symbol (text : String)
  deriving BEq, Inhabited, Repr

def symbols : List String :=
  ["&&", "||", "==", "!=", "<=", ">=", "!", "<", ">", "+", "-", "*", "/", "%", "?", ":", ".", ",", "(", ")", "[", "]", "{", "}"]

partial def quoted (quote : Char) (text : List Char) (acc : List Char := []) : Except String (String × List Char) :=
  match text with
  | [] => throw "unterminated string"
  | '\\' :: c :: rest =>
    let c := match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | c => c
    quoted quote rest (c :: acc)
  | c :: rest => if c == quote then pure (String.ofList acc.reverse, rest) else quoted quote rest (c :: acc)

partial def tokenize (text : List Char) : Except String (List Token) := do
  match text with
  | [] => pure []
  | c :: rest =>
    if c.isWhitespace then tokenize rest
    else if c.isDigit then
      let digits := text.takeWhile Char.isDigit
      let rest := (text.drop digits.length).dropWhile (· == 'u')
      return .int (String.ofList digits).toNat! :: (← tokenize rest)
    else if c.isAlpha || c == '_' then
      let word := String.ofList (text.takeWhile fun c => c.isAlphanum || c == '_')
      let token := if word == "in" then .symbol "in" else .ident word
      return token :: (← tokenize (text.drop word.length))
    else if c == '\'' || c == '"' then
      let (value, rest) ← quoted c rest
      return .string value :: (← tokenize rest)
    else
      let some symbol := symbols.find? (fun s => (String.ofList (text.take s.length)) == s)
        | throw s!"unexpected character {c}"
      return .symbol symbol :: (← tokenize (text.drop symbol.length))

abbrev Parser := StateT (List Token) (Except String)

def accept (symbol : String) : Parser Bool := do
  if (← get).head? == some (.symbol symbol) then modify List.tail; return true else return false

def expect (symbol : String) : Parser Unit := do
  unless ← accept symbol do throw s!"expected {symbol}"

partial def binaryLevel (operators : List String) (next : Parser Expr) : Parser Expr := do
  let mut left ← next
  repeat
    let some operator ← operators.findM? accept | break
    left := .binary operator left (← next)
  return left

partial def separated (closing : String) (item : Parser Expr) : Parser (List Expr) := do
  if ← accept closing then return []
  let mut items := [← item]
  while ← accept "," do items := items ++ [← item]
  expect closing
  return items

mutual

partial def expression : Parser Expr := do
  let test ← binaryLevel ["||"] (binaryLevel ["&&"] relation)
  if ← accept "?" then
    let yes ← expression
    expect ":"
    return .conditional test yes (← expression)
  return test

partial def relation : Parser Expr :=
  binaryLevel ["==", "!=", "<=", ">=", "<", ">", "in"] (binaryLevel ["+", "-"] (binaryLevel ["*", "/", "%"] unary))

partial def unary : Parser Expr := do
  if ← accept "!" then return .unary "!" (← unary)
  if ← accept "-" then return .unary "-" (← unary)
  member (← primary)

partial def member (target : Expr) : Parser Expr := do
  if ← accept "." then
    let .ident name :: rest ← get | throw "expected a field or method name"
    set rest
    if ← accept "(" then member (.call (some target) name (← separated ")" expression))
    else member (.select target name)
  else if ← accept "[" then
    let key ← expression
    expect "]"
    member (.index target key)
  else return target

partial def primary : Parser Expr := do
  match (← get) with
  | .int value :: rest => set rest; return .int value
  | .string value :: rest => set rest; return .string value
  | .ident "true" :: rest => set rest; return .bool true
  | .ident "false" :: rest => set rest; return .bool false
  | .ident name :: rest =>
    set rest
    if ← accept "(" then return .call none name (← separated ")" expression) else return .ident name
  | .symbol "(" :: rest =>
    set rest
    let inner ← expression
    expect ")"
    return inner
  | .symbol "[" :: rest => set rest; return .list (← separated "]" expression)
  | token :: _ => throw s!"unsupported syntax at {repr token}"
  | [] => throw "unexpected end of rule"

end

def parse (rule : String) : Except String Expr := do
  let (expr, rest) ← expression.run (← tokenize rule.toList)
  unless rest.isEmpty do throw s!"unsupported syntax at {repr rest.head!}"
  return expr

end Togepi.Cel
