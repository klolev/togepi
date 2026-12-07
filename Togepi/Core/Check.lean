module

public meta import Lean.Util.Recognizers
public meta import Lean.Elab.Tactic

@[expose] public section

namespace Togepi

open Lean

meta def stringLits? (e : Expr) : Option (List String) :=
  e.listLit?.map fun (_, xs) => xs.filterMap fun (x : Expr) => match x with
    | .lit (.strVal s) => some s
    | _ => none

open Elab Tactic Meta in
elab "names_absent " message:str : tactic => do
  let some (_, names, _) := (← instantiateMVars (← getMainTarget)).eq? | throwError "names_absent: unexpected goal"
  match stringLits? (← reduce names) with
  | some [] => evalTactic (← `(tactic| rfl))
  | some names => throwError "{message.getString}: {String.intercalate ", " names}"
  | none => throwError "{message.getString}: can't be checked at compile time because some values aren't known"

open Meta in
private meta unsafe def evalNamesUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

open Meta in
@[implemented_by evalNamesUnsafe]
private meta opaque evalNames (e : Expr) : MetaM (List String)

open Elab Tactic Meta in
elab "evaluated_absent " message:str : tactic => do
  let some (_, names, _) := (← instantiateMVars (← getMainTarget)).eq? | throwError "evaluated_absent: unexpected goal"
  if names.hasFVar || names.hasMVar then
    throwError "{message.getString}: can't be checked at compile time because some values aren't known"
  match ← evalNames names with
  | [] => evalTactic (← `(tactic| native_decide))
  | names => throwError "{message.getString}: {String.intercalate ", " names}"

end Togepi
