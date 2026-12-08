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

@[scoped term_elab Lean.Parser.Term.structInst]
meta def optionStructInstance : TermElab := fun stx expected? => do
  let some (inner, name) ← optionTarget? expected? | throwUnsupportedSyntax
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

end Togepi
