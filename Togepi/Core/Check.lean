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

end Togepi
