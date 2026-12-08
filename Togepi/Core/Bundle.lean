module

public import Togepi.Core.Object
public import Togepi.Core.Yaml

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

class ExclusiveClaims {N : Type} (α : N → Type) where
  exclusiveClaims {ns : N} : α ns → List ObjectId

instance (priority := low) {α : N → Type} : ExclusiveClaims α := ⟨fun _ => []⟩

structure AnyObject where
  id : ObjectId
  json : Json
  exclusiveClaims : List ObjectId := []

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] :
    CoeOut (Object (N := N) α ns l a) AnyObject :=
  ⟨fun o => ⟨o.id, toJson o, ExclusiveClaims.exclusiveClaims o.body⟩⟩

def Bundle.undeclaredNamespaces (objects : List AnyObject) : List Namespace :=
  let declared := Namespace.builtin ++ (objects.filter (·.id.isNamespace)).map (·.id.name)
  ((objects.filterMap (·.id.ns)).filter (!declared.contains ·)).eraseDups

def Bundle.Valid (objects : List AnyObject) : Prop :=
  (objects.map (·.id)).Nodup ∧ (objects.flatMap (·.exclusiveClaims)).Nodup ∧ Bundle.undeclaredNamespaces objects = []

instance : Decidable (Bundle.Valid objects) := by unfold Bundle.Valid; infer_instance

def Bundle.problems (objects : List AnyObject) : List String :=
  let ids := objects.map (·.id)
  let claims := objects.flatMap (·.exclusiveClaims)
  let claimProblems := (claims.filter fun c => claims.count c > 1).eraseDups.map fun claim =>
    let users := objects.filter (·.exclusiveClaims.contains claim) |>.map (toString ·.id)
    s!"ReadWriteOnce claim {claim} is mounted by more than one workload: {String.intercalate ", " users}"
  (ids.filter fun i => ids.count i > 1).eraseDups.map (s!"duplicate object {·}") ++ claimProblems
    ++ (Bundle.undeclaredNamespaces objects).map fun ns => s!"namespace {ns} is not in the manifest: add Namespace.object \"{ns}\""

open Lean Elab Tactic Meta

private meta unsafe def evalProblemsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

@[implemented_by evalProblemsUnsafe]
private meta opaque evalProblems (e : Expr) : MetaM (List String)

elab "valid_bundle" : tactic => do
  let objects := (← instantiateMVars (← getMainTarget)).appArg!
  unless objects.hasFVar || objects.hasMVar do
    let problems ← evalProblems (mkApp (.const ``Bundle.problems []) objects)
    unless problems.isEmpty do
      throwError "invalid bundle:\n{String.intercalate "\n" problems}"
  evalTactic (← `(tactic| decide))

structure Bundle where
  objects : List AnyObject

instance : Append Bundle := ⟨fun a b => ⟨a.objects ++ b.objects⟩⟩

instance : ToJson Bundle where
  toJson b := toJson (b.objects.map (·.json))

structure Manifest where
  bundle : Bundle
  valid : Bundle.Valid bundle.objects := by valid_bundle

instance : ToJson Manifest where
  toJson m := toJson m.bundle

def ObjectId.applyPhase (id : ObjectId) : Nat :=
  if id.isNamespace then 0
  else if id.gvk.group == "apiextensions.k8s.io" && id.gvk.kind == "CustomResourceDefinition" then 1
  else 2

def Manifest.ordered (m : Manifest) : List AnyObject :=
  m.bundle.objects.mergeSort (·.id.applyPhase ≤ ·.id.applyPhase)

def Manifest.toYaml (m : Manifest) : String := Json.toYamlDocuments (m.ordered.map (·.json))

end Togepi
