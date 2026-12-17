module

public import Togepi.Core.Field
public meta import Lean.Elab.Command
public meta import Lean.Elab.Deriving.Basic

@[expose] public section

namespace Togepi

structure KeyField where
  name : String
  optional : Bool
  sensitive : Bool
  expects : String
  accepts : String → Bool
  samples : String → String × String

def KeyField.of (α : Type) [Field α] (name : String) (optional : Bool) : KeyField where
  name
  optional
  sensitive := Field.sensitive α
  expects := Field.expects α
  accepts text := ((Field.read text : Option α)).isSome
  samples label := let (first, second) := Field.samples (α := α) label; (Field.text first, Field.text second)

class Keys (K : Type) where
  Key : Type
  name : Key → String
  optional : Key → Bool
  toStringMap : K → StringMap
  ofList : List (String × String) → Option K
  fields : List KeyField

def Keys.sensitive (K : Type) [Keys K] : Bool := (Keys.fields K).any (·.sensitive)

instance : Keys StringMap where
  Key := String
  name := id
  optional _ := false
  toStringMap := id
  ofList pairs := if unique : (pairs.map (·.1)).Nodup then some ⟨pairs, unique⟩ else none
  fields := []

open Lean Elab Command Meta

private meta def fieldTypes (structName : Name) (fields : Array Name) : CommandElabM (Array (Term × Bool)) := liftTermElabM do
  fields.mapM fun f => do
    forallTelescope (← inferType (← mkConstWithLevelParams (structName ++ f))) fun _ type => do
      let (stored, optional) := match type.getAppFnArgs with
        | (``Option, #[inner]) => (inner, true)
        | _ => (type, false)
      unless (← synthInstance? (← mkAppM ``Field #[stored])).isSome do
        throwError "field {f} of {structName} can't be stored as text: {stored} has no Field instance"
      return (← PrettyPrinter.delab stored, optional)

meta def deriveKeys (structName : Name) (renames : Array (Name × String) := #[]) : CommandElabM Unit := do
  let env ← getEnv
  unless isStructure env structName do throwError "{structName} is not a structure"
  let fields := getStructureFieldsFlattened env structName (includeSubobjectFields := false)
  for (f, _) in renames do
    unless fields.contains f do throwError "{structName} has no field {f}"
  let keyType := mkIdent (structName ++ `Key)
  let constructors := fields.map fun f => mkIdent (structName ++ `Key ++ f)
  let projections := fields.map fun f => mkIdent (structName ++ f)
  let keyNames := fields.map fun f => Syntax.mkStrLit ((renames.find? (·.1 == f)).map (·.2) |>.getD f.toString)
  let ctorDecls := fields.map mkIdent
  let keyDecl := mkIdent (`_root_ ++ structName ++ `Key)
  let types ← fieldTypes structName fields
  let optional := types.map (·.2)
  let optionalLits ← optional.mapM fun o => if o then `(true) else `(false)
  let values ← (projections.zip optional).mapM fun (projection, o) =>
    if o then `(($projection value).map Field.text) else `(some (Field.text ($projection value)))
  let fieldIds := fields.map mkIdent
  let readValues ← (keyNames.zip optional).mapM fun (keyName, o) =>
    if o then `((← (List.lookup $keyName pairs).mapM Field.read)) else `((← List.lookup $keyName pairs >>= Field.read))
  let stored := types.map (·.1)
  elabCommand (← `(inductive $keyDecl where $[| $ctorDecls:ident]* deriving DecidableEq, Repr))
  elabCommand (← `(instance : Keys $(mkIdent structName) where
    Key := $keyType
    name key := match key with $[| $constructors => $keyNames]*
    optional key := match key with $[| $constructors => $optionalLits]*
    toStringMap value := (KeyMap.ofList [$[($keyNames, ($values : Option String))],*]).filterMap id
    ofList pairs := do return { $[$fieldIds:ident := $readValues],* }
    fields := [$[KeyField.of $stored $keyNames $optionalLits],*]))
  elabCommand (← `(instance : Lean.ToJson $(mkIdent structName) := ⟨fun value => Lean.toJson (Keys.toStringMap value)⟩))

meta initialize registerDerivingHandler ``Keys fun declNames => do
  declNames.forM (deriveKeys ·)
  return true

syntax "keysOf " ident " where" many1Indent(ppLine ident " := " str) : command

elab_rules : command
  | `(keysOf $target:ident where $[$fields:ident := $names:str]*) => do
    deriveKeys (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target)
      (fields.zip names |>.map fun (f, n) => (f.getId, n.getString))

class HasKeys {N : Type} (α : N → Type) where
  Data : Type
  [dataKeys : Keys Data]

attribute [reducible, instance] HasKeys.dataKeys

end Togepi
