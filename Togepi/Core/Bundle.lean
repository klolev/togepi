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
  declaredIn : Option Namespace := none
  recreateOnChange : Bool := false

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] :
    CoeOut (Object (N := N) α ns l a) AnyObject :=
  ⟨fun o =>
    { id := o.id, json := toJson o, exclusiveClaims := ExclusiveClaims.exclusiveClaims o.body
      recreateOnChange := o.metadata.recreateOnChange }⟩

def Bundle.declaredNamespaces (objects : List AnyObject) : List Namespace :=
  (objects.filter (·.id.isNamespace)).map (·.id.name)

def Bundle.undeclaredNamespaces (objects : List AnyObject) : List Namespace :=
  let declared := Namespace.builtin ++ Bundle.declaredNamespaces objects
  ((objects.filterMap (·.id.ns)).filter (!declared.contains ·)).eraseDups

def AnyObject.misplaced (o : AnyObject) : Bool := o.declaredIn.isSome && o.declaredIn != o.id.ns

def Bundle.Valid (objects : List AnyObject) : Prop :=
  (objects.map (·.id)).Nodup ∧ (objects.flatMap (·.exclusiveClaims)).Nodup
    ∧ Bundle.undeclaredNamespaces objects = []
    ∧ (Bundle.declaredNamespaces objects).filter Namespace.builtin.contains = []
    ∧ objects.any (·.misplaced) = false

instance : Decidable (Bundle.Valid objects) := by unfold Bundle.Valid; infer_instance

def Bundle.problems (objects : List AnyObject) : List String :=
  let ids := objects.map (·.id)
  let claims := objects.flatMap (·.exclusiveClaims)
  let claimProblems := (claims.filter fun c => claims.count c > 1).eraseDups.map fun claim =>
    let users := objects.filter (·.exclusiveClaims.contains claim) |>.map (toString ·.id)
    s!"ReadWriteOnce claim {claim} is mounted by more than one workload: {String.intercalate ", " users}"
  let duplicate (id : ObjectId) :=
    if id.isNamespace then s!"namespace {id.name} is declared more than once" else s!"duplicate object {id}"
  (ids.filter fun i => ids.count i > 1).eraseDups.map duplicate ++ claimProblems
    ++ (Bundle.undeclaredNamespaces objects).map (fun ns => s!"namespace {ns} is not declared: use namespaced \"{ns}\" do …")
    ++ ((Bundle.declaredNamespaces objects).filter Namespace.builtin.contains).eraseDups.map
      (s!"namespace {·} is built in and can't be declared")
    ++ (objects.filter (·.misplaced)).map fun o =>
      let place := (o.id.ns.map (s!"in namespace {·}")).getD "cluster-scoped"
      s!"{o.id} is {place} but declared in namespace {o.declaredIn.getD ""}"

open Lean Elab Tactic Meta

private meta unsafe def evalProblemsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

@[implemented_by evalProblemsUnsafe]
private meta opaque evalProblems (e : Expr) : MetaM (List String)

elab "valid_bundle" : tactic => do
  let objects := (← instantiateMVars (← getMainTarget)).appArg!
  if objects.hasSyntheticSorry then return ← admitGoal (← getMainGoal)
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
