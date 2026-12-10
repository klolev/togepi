module

public import Togepi.Core.KeyMap
public import Togepi.Core.Regex

@[expose] public section

namespace Togepi

class Validations {N : Type} (α : N → Type) where
  violations {ns : N} : α ns → List String

instance (priority := low) {α : N → Type} : Validations α := ⟨fun _ => []⟩

namespace Cel

def and : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def all (values : List α) (test : α → Option Bool) : Option Bool := values.foldr (and <| test ·) (some true)

def any (values : List α) (test : α → Option Bool) : Option Bool := values.foldr (or <| test ·) (some false)

def map2 (f : α → β → γ) (first : Option α) (second : Option β) : Option γ := do pure (f (← first) (← second))

def divide (numerator denominator : Option Int) : Option Int := do
  let denominator ← denominator
  if denominator == 0 then none else pure ((← numerator).tdiv denominator)

def remainder (numerator denominator : Option Int) : Option Int := do
  let denominator ← denominator
  if denominator == 0 then none else pure ((← numerator).tmod denominator)

def present (values : List α) : Option (List α) := if values.isEmpty then none else some values

def startsWith (text part : String) : Bool := text.startsWith part

def endsWith (text part : String) : Bool := text.endsWith part

def contains (text part : String) : Bool := part.isEmpty || (text.splitOn part).length > 1

def lowerAscii (text : String) : String := text.map Char.toLower

def check (rule : Option Bool) (message : String) : List String := if rule == some true then [] else [message]

end Cel
end Togepi
