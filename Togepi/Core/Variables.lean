module

@[expose] public section

namespace Togepi

structure Placeholder where
  name : String
  default : Option String
  text : String

def placeholders (text : String) : List Placeholder :=
  (text.splitOn "${").drop 1 |>.filterMap fun rest => do
    let inner ← (rest.splitOn "}").head?
    guard ((rest.splitOn "}").length > 1)
    let name := String.ofList (inner.toList.takeWhile fun c => c.isAlphanum || c == '_')
    guard (!name.isEmpty)
    let tail := (inner.drop name.length).toString
    let default := if tail.startsWith ":=" || tail.startsWith ":-" then some (tail.drop 2).toString
      else if tail.startsWith "=" || tail.startsWith "-" then some (tail.drop 1).toString else none
    guard (tail.isEmpty || default.isSome)
    return ⟨name, default, "${" ++ inner ++ "}"⟩

def substituteVariables (text : String) (values : List (String × String)) : String :=
  (placeholders text).foldl (init := text) fun text p =>
    match values.lookup p.name with
    | some value => text.replace (p.text : String) value
    | none => text

end Togepi
