module

public import Togepi.Core.Object
public import Togepi.Core.Yaml
public import Togepi.Admission

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

class ExclusiveClaims {N : Type} (α : N → Type) where
  exclusiveClaims {ns : N} : α ns → List ObjectId

instance (priority := low) {α : N → Type} : ExclusiveClaims α := ⟨fun _ => []⟩

inductive ReadyCheck
  | condition (name : String)
  | jsonPath (path value : String)
  | rollout
  deriving DecidableEq, Repr

class Readiness {N : Type} (α : N → Type) where
  readiness : Option ReadyCheck

instance (priority := low) {α : N → Type} : Readiness α := ⟨none⟩

def ObjectId.isCustomResourceDefinition (id : ObjectId) : Bool :=
  id.gvk.group == "apiextensions.k8s.io" && id.gvk.kind == "CustomResourceDefinition"

def ObjectId.readiness? (id : ObjectId) : Option ReadyCheck :=
  if id.isCustomResourceDefinition then some (.condition "Established")
  else if id.isNamespace then some (.jsonPath "{.status.phase}" "Active")
  else if id.gvk.group == "apps" && ["Deployment", "StatefulSet", "DaemonSet"].contains id.gvk.kind then some .rollout
  else none

structure Kubeconfig where
  context : Option String := none
  path : Option String := none
  name : Option String := none
  contents : Option String := none
  deriving DecidableEq, Repr

instance : Coe String Kubeconfig := ⟨fun context => { context }⟩

def Kubeconfig.ofContents (name contents : String) : Kubeconfig := { name, contents }

instance : ToString Kubeconfig where
  toString k := k.name.getD (k.context.getD "current context" ++ (k.path.map (s!" of {·}")).getD "")

structure LiveObject where
  cluster : Kubeconfig
  id : ObjectId
  deriving DecidableEq

instance : ToString LiveObject := ⟨fun live => s!"{live.id} in {live.cluster}"⟩

structure Read (α : Type) where
  reads : List LiveObject
  run : (LiveObject → Option Json) → Option α

instance : Applicative Read where
  pure value := ⟨[], fun _ => some value⟩
  map f read := ⟨read.reads, fun lookup => f <$> read.run lookup⟩
  seq f read := ⟨f.reads ++ (read ()).reads, fun lookup => f.run lookup <*> (read ()).run lookup⟩

def Read.select (choice : Read (β ⊕ α)) (handler : Read (β → α)) : Read α :=
  ⟨choice.reads ++ handler.reads, fun lookup => do
    match ← choice.run lookup with
    | .inr value => return value
    | .inl value => return (← handler.run lookup) value⟩

class Readable {N : Type} (α : N → Type) where
  Data : Type
  decode : Json → Option Data

def Kubeconfig.read [Scope N] [Kind α] [Readable α] (cluster : Kubeconfig) (ref : Reference (N := N) α ns) :
    Read (Readable.Data α) :=
  let live : LiveObject := ⟨cluster, ref.id⟩
  ⟨[live], fun lookup => lookup live >>= Readable.decode (α := α)⟩

def Kubeconfig.read? [Scope N] [Kind α] [Readable α] (cluster : Kubeconfig) (ref : Reference (N := N) α ns) :
    Read (Option (Readable.Data α)) :=
  let live : LiveObject := ⟨cluster, ref.id⟩
  ⟨[live], fun lookup => some (lookup live >>= Readable.decode (α := α))⟩

structure Chart where
  archive : String
  release : String
  values : Json
  releaseNamespace : Namespace
  deriving BEq

structure AnyObject where
  id : ObjectId
  json : Json
  exclusiveClaims : List ObjectId := []
  declaredIn : Option Namespace := none
  recreateOnChange : Bool := false
  cluster : Option Kubeconfig := none
  stage : Nat := 0
  readiness : Option ReadyCheck := none
  dependsOn : List ObjectId := []
  chart : Option Chart := none

def AnyObject.readyCheck? (o : AnyObject) : Option ReadyCheck := o.readiness <|> o.id.readiness?


instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut (Object (N := N) α ns l a) AnyObject :=
  ⟨fun o =>
    { id := o.id, json := toJson o, exclusiveClaims := ExclusiveClaims.exclusiveClaims o.body
      recreateOnChange := o.metadata.recreateOnChange, readiness := Readiness.readiness α }⟩

def AnyObject.key (o : AnyObject) : Option Kubeconfig × ObjectId := (o.cluster, o.id)

def AnyObject.claimKeys (o : AnyObject) : List (Option Kubeconfig × ObjectId) := o.exclusiveClaims.map (o.cluster, ·)

def AnyObject.misplaced (o : AnyObject) : Bool := o.declaredIn.isSome && o.declaredIn != o.id.ns

def Bundle.clusters (objects : List AnyObject) : List (Option Kubeconfig) := (objects.map (·.cluster)).eraseDups

def Bundle.declaredNamespaces (objects : List AnyObject) : List Namespace :=
  (objects.filter (·.id.isNamespace)).map (·.id.name)

def Bundle.undeclaredNamespaces (objects : List AnyObject) : List (Option Kubeconfig × Namespace) :=
  (Bundle.clusters objects).flatMap fun cluster =>
    let members := objects.filter (·.cluster == cluster)
    let declared := Namespace.builtin ++ Bundle.declaredNamespaces members
    ((members.filterMap (·.id.ns)).filter (!declared.contains ·)).eraseDups.map (cluster, ·)

def Bundle.unclustered (objects : List AnyObject) : List AnyObject :=
  if objects.any (·.cluster.isSome) then objects.filter (·.cluster.isNone) else []

def Bundle.Valid (objects : List AnyObject) : Prop :=
  (objects.map (·.key)).Nodup ∧ (objects.flatMap (·.claimKeys)).Nodup
    ∧ Bundle.undeclaredNamespaces objects = []
    ∧ (Bundle.declaredNamespaces objects).filter Namespace.builtin.contains = []
    ∧ objects.any (·.misplaced) = false
    ∧ (Bundle.unclustered objects).isEmpty = true

instance : Decidable (Bundle.Valid objects) := by unfold Bundle.Valid; infer_instance

def clusterSuffix : Option Kubeconfig → String
  | none => ""
  | some cluster => s!" in {cluster}"

def Bundle.problems (objects : List AnyObject) : List String :=
  let keys := objects.map (·.key)
  let claims := objects.flatMap (·.claimKeys)
  let duplicate : Option Kubeconfig × ObjectId → String
    | (cluster, id) => (if id.isNamespace then s!"namespace {id.name} is declared more than once"
        else s!"duplicate object {id}") ++ clusterSuffix cluster
  let claimProblem : Option Kubeconfig × ObjectId → String
    | (cluster, claim) =>
      let users := objects.filter (fun o => o.cluster == cluster && o.exclusiveClaims.contains claim)
      s!"ReadWriteOnce claim {claim}{clusterSuffix cluster} is mounted by more than one workload: {String.intercalate ", " (users.map (toString ·.id))}"
  (keys.filter fun k => keys.count k > 1).eraseDups.map duplicate
    ++ (claims.filter fun c => claims.count c > 1).eraseDups.map claimProblem
    ++ (Bundle.undeclaredNamespaces objects).map (fun (cluster, ns) =>
      s!"namespace {ns} is not declared{clusterSuffix cluster}: use namespaced \"{ns}\" do …")
    ++ ((Bundle.declaredNamespaces objects).filter Namespace.builtin.contains).eraseDups.map
      (s!"namespace {·} is built in and can't be declared")
    ++ (objects.filter (·.misplaced)).map (fun o =>
      let place := (o.id.ns.map (s!"in namespace {·}")).getD "cluster-scoped"
      s!"{o.id} is {place} but declared in namespace {o.declaredIn.getD ""}")
    ++ (Bundle.unclustered objects).map (s!"{·.id} is outside every kubeconfig block, but other objects are in one")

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

structure Deferred where
  stage : Nat
  waits : List ObjectId
  read : Read (List AnyObject)

def Deferred.resolve (deferred : Deferred) (lookup : LiveObject → Option Json) : Option (List AnyObject) :=
  (deferred.read.run lookup).map (·.map fun o =>
    { o with stage := o.stage + deferred.stage, dependsOn := (o.dependsOn ++ deferred.waits).eraseDups })

structure Manifest where
  bundle : Bundle
  deferred : List Deferred := []
  valid : Bundle.Valid bundle.objects := by valid_bundle

instance : ToJson Manifest where
  toJson m := toJson m.bundle

def ObjectId.applyPhase (id : ObjectId) : Nat := installPhase id.gvk.kind

def Bundle.ordered (objects : List AnyObject) : List AnyObject :=
  objects.mergeSort fun a b => a.stage < b.stage || (a.stage == b.stage && a.id.applyPhase ≤ b.id.applyPhase)

def Manifest.ordered (m : Manifest) : List AnyObject := Bundle.ordered m.bundle.objects

def Manifest.toYaml (m : Manifest) : String :=
  let reads := (m.deferred.flatMap (·.read.reads)).eraseDups.map (s!"# reads {·} when applied\n")
  String.join reads ++ "---\n".intercalate ((Bundle.clusters m.ordered).map fun cluster =>
    (cluster.map (s!"# {·}\n")).getD "" ++ Json.toYamlDocuments ((m.ordered.filter (·.cluster == cluster)).map (·.json)))

end Togepi
