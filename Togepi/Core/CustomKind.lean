module

public import Togepi.Core.Bundle

@[expose] public section

open Lean (Json ToJson toJson FromJson fromJson?)

namespace Togepi

/-- Gives an object from a chart the rules generated for its custom resource definition. -/
structure CustomKind where
  gvk : GVK
  attach : AnyObject → AnyObject

@[noinline, nospecialize] def CustomKind.of {N : Type} [Inhabited N] (gvk : GVK) (α : N → Type) [FromJson (α default)] [Validations α] [Transitions α] [Origin α] :
    CustomKind where
  gvk
  attach object := match (fromJson? object.json : Except String (α default)) with
    | .ok value => { object with
        problems := object.problems ++ (Validations.violations object.id.name value).map (s!"{object.id}: {·}")
        transitions := (Transitions.violations object.id.name · value)
        prune := Transitions.prune α, origin := Origin.version α }
    | .error message =>
      if object.problems.isEmpty then { object with problems := [s!"{object.id} doesn't fit its types: {message}"] } else object

end Togepi
