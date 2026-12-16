module

public meta import Lean.Elab.Term

@[expose] public section

namespace Togepi

open Lean Elab Term Meta

meta def optionTarget? (expected? : Option Expr) : TermElabM (Option (Expr × Name)) := do
  let some expected := expected? | return none
  let_expr Option inner := ← whnfR (← instantiateMVars expected) | return none
  let some name := (← whnfR inner).getAppFn.constName? | return none
  return some (inner, name)

meta def fieldType? (type : Expr) (path : List Name) : MetaM (Option Expr) := do
  let type ← whnfR type
  match path with
  | [] => return some type
  | name :: rest =>
    let type ← match_expr type with
      | Option inner => whnfR inner
      | _ => pure type
    let some structure' := type.getAppFn.constName? | return none
    unless isStructure (← getEnv) structure' && (findField? (← getEnv) structure' name).isSome do return none
    withLocalDeclD `value type fun value => do
      let type ← inferType (← mkProjection value name)
      if type.containsFVar value.fvarId! then return none
      fieldType? type rest

meta def wrapLists (type : Expr) (stx : Syntax) : MetaM (Option Syntax) := do
  let mut changed := false
  let mut fields := #[]
  for field in stx[2][0].getArgs do
    let definition := field[1][2]
    if definition[2].isOfKind ``«term[_]» then
      let path := (field[0][0].getId :: field[0][1].getArgs.toList.map (·[1].getId)).flatMap Name.components
      let listed ← match ← fieldType? type path with
        | some type => match_expr type with
          | Option inner => (·.isAppOf ``List) <$> whnfR inner
          | _ => pure false
        | none => pure false
      if listed then
        changed := true
        let wrapped ← `(some $(⟨definition[2]⟩))
        fields := fields.push (field.setArg 1 (field[1].setArg 2 (definition.setArg 2 wrapped)))
        continue
    fields := fields.push field
  return if changed then some (stx.setArg 2 (stx[2].setArg 0 (stx[2][0].setArgs fields))) else none

@[scoped term_elab Lean.Parser.Term.structInst]
meta def optionStructInstance : TermElab := fun stx expected? => do
  let some (inner, name) ← optionTarget? expected? | do
    let some expected := expected? | throwUnsupportedSyntax
    let some wrapped ← wrapLists (← instantiateMVars expected) stx | throwUnsupportedSyntax
    elabTerm wrapped expected?
  unless isStructure (← getEnv) name do throwUnsupportedSyntax
  elabTerm (← `(some ($(⟨stx⟩) : $(← exprToSyntax inner)))) expected?

@[scoped term_elab Lean.Parser.Term.dotIdent]
meta def optionDotIdent : TermElab := fun stx expected? => do
  let some (inner, name) ← optionTarget? expected? | throwUnsupportedSyntax
  let field := stx[1].getId
  let env ← getEnv
  if env.contains (``Option ++ field) || !env.contains (name ++ field) then throwUnsupportedSyntax
  elabTerm (← `(some ($(⟨stx⟩) : $(← exprToSyntax inner)))) expected?

scoped instance [OfNat α n] : OfNat (Option α) n := ⟨some (OfNat.ofNat n)⟩
scoped instance [OfScientific α] : OfScientific (Option α) := ⟨fun mantissa sign exponent => some (OfScientific.ofScientific mantissa sign exponent)⟩

end Togepi
