module

public import Togepi.Core.KeyMap
public meta import Lean.Elab.Command
public meta import Lean.Elab.Deriving.Basic

@[expose] public section

namespace Togepi

class Keys (K : Type) where
  Key : Type
  name : Key → String
  optional : Key → Bool
  toStringMap : K → StringMap
  ofList : List (String × String) → Option K

instance : Keys StringMap where
  Key := String
  name := id
  optional _ := false
  toStringMap := id
  ofList pairs := if unique : (pairs.map (·.1)).Nodup then some ⟨pairs, unique⟩ else none

open Lean Elab Command Meta

private meta def optionalFields (structName : Name) (fields : Array Name) : CommandElabM (Array Bool) := liftTermElabM do
  let string := Expr.const ``String []
  fields.mapM fun f => do
    forallTelescope (← inferType (← mkConstWithLevelParams (structName ++ f))) fun _ type => do
      if ← isDefEq type string then return false
      if ← isDefEq type (mkApp (.const ``Option [0]) string) then return true
      throwError "field {f} of {structName} must be a String or Option String, but has type {type}"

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
  let optional ← optionalFields structName fields
  let optionalLits ← optional.mapM fun o => if o then `(true) else `(false)
  let values ← (projections.zip optional).mapM fun (projection, o) =>
    if o then `($projection value) else `(some ($projection value))
  let fieldIds := fields.map mkIdent
  let readValues ← (keyNames.zip optional).mapM fun (keyName, o) =>
    if o then `(List.lookup $keyName pairs) else `((← List.lookup $keyName pairs))
  elabCommand (← `(inductive $keyDecl where $[| $ctorDecls:ident]* deriving DecidableEq, Repr))
  elabCommand (← `(instance : Keys $(mkIdent structName) where
    Key := $keyType
    name key := match key with $[| $constructors => $keyNames]*
    optional key := match key with $[| $constructors => $optionalLits]*
    toStringMap value := (KeyMap.ofList [$[($keyNames, ($values : Option String))],*]).filterMap id
    ofList pairs := do return { $[$fieldIds:ident := $readValues],* }))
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
