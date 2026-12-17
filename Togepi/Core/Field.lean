module

public import Lean.Data.Json
public import Togepi.Core.KeyMap
public meta import Lean.Elab.Command
public meta import Lean.Elab.Deriving.Basic

@[expose] public section

namespace Togepi

/-- A type whose values are stored as text in ConfigMaps and Secrets. `samples` are two different ones. -/
class Field (α : Type) where
  text : α → String
  read : String → Option α
  expects : String
  samples : String → α × α
  sensitive : Bool := false

instance : Field String := ⟨id, some, "text", fun name => (s!"<{name}>", s!"<another {name}>"), false⟩
instance : Field Nat := ⟨toString, String.toNat?, "a whole number", fun _ => (1, 2), false⟩
instance : Field Int := ⟨toString, String.toInt?, "a whole number", fun _ => (1, 2), false⟩
instance : Field Bool where
  text value := if value then "true" else "false"
  read | "true" => some true | "false" => some false | _ => none
  expects := "true or false"
  samples _ := (false, true)

structure Sensitive (α : Type) where
  reveal : α
  deriving DecidableEq

instance : Coe α (Sensitive α) := ⟨Sensitive.mk⟩
instance : ToString (Sensitive α) := ⟨fun _ => "<sensitive>"⟩
instance : Repr (Sensitive α) := ⟨fun _ _ => "<sensitive>"⟩

instance [Field α] : Field (Sensitive α) where
  text value := Field.text value.reveal
  read text := (Field.read text).map Sensitive.mk
  expects := Field.expects α
  samples name := let both : α × α := Field.samples name; (⟨both.1⟩, ⟨both.2⟩)
  sensitive := true

open Lean Elab Command Meta

meta initialize registerDerivingHandler ``Field fun declNames => do
  for name in declNames do
    let some (.inductInfo info) := (← getEnv).find? name | return false
    for constructor in info.ctors do
      unless (← liftTermElabM (getConstInfoCtor constructor)).numFields == 0 do
        throwError "only choices without arguments can derive Field, but {constructor} has some"
    let some last := info.ctors.getLast? | throwError "{name} has no choices"
    let names := info.ctors.toArray.map fun constructor => Syntax.mkStrLit constructor.getString!
    let choices := info.ctors.toArray.map mkCIdent
    elabCommand (← `(instance : Field $(mkCIdent name) where
      text value := match value with $[| $choices => $names]*
      read text := List.lookup text [$[($names, $choices)],*]
      expects := $(Syntax.mkStrLit (" or ".intercalate (info.ctors.map (·.getString!))))
      samples _ := ($(mkCIdent info.ctors.head!), $(mkCIdent last))))
  return true

end Togepi
