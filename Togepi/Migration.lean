module

public import Togepi.Core.Bundle
public import Togepi.Immutable

@[expose] public section

open Lean (Json)

namespace Togepi.Migration

abbrev Key := Option String × ObjectId

def clusterKind : GVK := ⟨"togepi", "", "Cluster"⟩

def platformKind : GVK := ⟨"togepi", "", "Platform"⟩

def Key.describe (key : Key) : String :=
  match key.1 with
  | some parent => if key.2.gvk == clusterKind then s!"cluster {key.2.name} under {parent}" else s!"{key.2} on {parent}"
  | none => if key.2.gvk == platformKind then s!"platform {key.2.name}" else toString key.2


structure Entry where
  cluster : Option String
  id : ObjectId
  json : Json
  owner : Option Key := none
  managed : Bool := true
  transitions : Json → List String := fun _ => []
  prune : Option (Json → Except String Json) := none
  origin : Option String := none
  converted : Bool := false

def _root_.Togepi.ObjectId.unversioned (id : ObjectId) : ObjectId := { id with gvk := { id.gvk with version := "" } }

def Entry.persistent (entry : Entry) : Bool :=
  entry.id.gvk.group == "" && (entry.id.gvk.kind == "PersistentVolumeClaim" || supplied entry.json)

def Entry.key (entry : Entry) : Key := (entry.cluster, entry.id.unversioned)

def Entry.defines (definition : Json) (gvk : GVK) : Bool :=
  let spec := definition.getObjValD "spec"
  spec.getObjValD "group" == .str gvk.group && (spec.getObjValD "names").getObjValD "kind" == .str gvk.kind

def Entry.owns (owner entry : Entry) : Bool :=
  owner.key != entry.key && (entry.owner == some owner.key || owner.cluster == entry.cluster &&
    ((owner.id.isNamespace && entry.id.ns == some owner.id.name)
      || (owner.id.isCustomResourceDefinition && Entry.defines owner.json entry.id.gvk)))

abbrev State := List Entry

def Entry.changes (previous entry : Entry) : List String :=
  (Immutable.changes entry.id previous.json entry.json).map (s!"{·} can't change")
    ++ if previous.converted then [] else entry.transitions previous.json

structure Policy where
  acknowledged : List ObjectId := []

def State.lookup (state : State) (key : Key) : Option Entry := state.find? (·.key == key)

def State.put (state : State) (entry : Entry) : State := state.filter (·.key != entry.key) ++ [entry]

def State.orphan (state : State) (key : Key) : State := state.filter (·.key != key)

def State.cascade (state : State) (key : Key) : List Entry :=
  let rec grow : Nat → List Entry → List Entry
    | 0, found => found
    | fuel + 1, found =>
      let more := state.filter fun entry => !found.any (·.key == entry.key) && found.any (·.owns entry)
      if more.isEmpty then found else grow fuel (found ++ more)
  grow state.length (state.filter (·.key == key))

def State.collect (state : State) (key : Key) : State :=
  let removed := (state.cascade key).map (·.key)
  state.filter fun entry => !removed.contains entry.key

def State.lost (state : State) (key : Key) (policy : Policy) : List Key :=
  ((state.cascade key).filter fun entry => entry.persistent && !policy.acknowledged.contains entry.id).map (·.key)

def State.nested (state : State) (parents : List (String × String)) : State :=
  let node (name : String) : ObjectId := ⟨clusterKind, name, none⟩
  let owned := state.map fun entry => match entry.cluster.bind (List.lookup · parents) with
    | some parent => if entry.owner.isSome then entry else { entry with owner := some (some parent, node entry.cluster.get!) }
    | none => entry
  parents.map (fun (name, parent) =>
    { cluster := some parent, id := node name, json := .null
      owner := (List.lookup parent parents).map ((some ·, node parent)) }) ++ owned

def State.parentIn (state : State) (name : String) : Option (Option String) :=
  (state.find? fun entry => entry.id.gvk == clusterKind && entry.id.name == name).map (·.cluster)

def State.moves (deployed desired : State) (declared : List String) : List String :=
  deployed.filterMap fun entry => do
    guard (entry.id.gvk == clusterKind && declared.contains entry.id.name)
    let target := (desired.parentIn entry.id.name).getD none
    guard (target != entry.cluster)
    let place := match target with
      | some parent => s!"under {parent}"
      | none => "to the top level"
    return s!"cluster {entry.id.name} moves from under {entry.cluster.getD ""} {place}, so nothing on it is deleted"

def State.moved (deployed desired : State) (declared : List String) : State :=
  let parentIn := desired.parentIn
  let relocated (key : Key) : Option Key :=
    if key.2.gvk != clusterKind then some key else match parentIn key.2.name with
      | some parent => some (parent, key.2)
      | none => if declared.contains key.2.name then none else some key
  deployed.filterMap fun entry => do
    let (cluster, _) ← relocated entry.key
    return { entry with cluster, owner := entry.owner.bind relocated }

def State.managed (state : State) : List Key := (state.filter (·.managed)).map (·.key)

/-- Takes out of the manifest's hands what is now supplied from outside. -/
def State.handedOver (deployed desired : State) : State :=
  deployed.map fun entry => match desired.lookup entry.key with
    | some target => if target.managed then entry else target
    | none => entry

def State.same (state target : State) : Bool :=
  (state.managed ++ target.managed).all fun key => (state.lookup key).map (·.json) == (target.lookup key).map (·.json)

inductive Step (policy : Policy) : State → State → Type
  | create {state : State} (entry : Entry) (absent : state.lookup entry.key = none) :
      Step policy state (state.put entry)
  | update {state : State} (entry previous : Entry) (present : state.lookup entry.key = some previous)
      (allowed : previous.changes entry = []) : Step policy state (state.put entry)
  | replace {state : State} (entry previous : Entry) (present : state.lookup entry.key = some previous)
      (safe : state.lost entry.key policy = []) : Step policy state ((state.collect entry.key).put entry)
  | delete {state : State} (key : Key) (present : (state.lookup key).isSome) (safe : state.lost key policy = []) :
      Step policy state (state.collect key)
  | orphan {state : State} (key : Key) (present : (state.lookup key).isSome) : Step policy state (state.orphan key)
  | await {state : State} (key : Key) (present : (state.lookup key).isSome) : Step policy state state

inductive Steps (policy : Policy) : State → State → Type
  | done {state : State} : Steps policy state state
  | step {first second last : State} : Step policy first second → Steps policy second last → Steps policy first last

def Steps.snoc {policy : Policy} {first middle last : State} :
    Steps policy first middle → Step policy middle last → Steps policy first last
  | .done, final => .step final .done
  | .step next rest, final => .step next (rest.snoc final)

structure Plan (policy : Policy) (deployed manifest : State) where
  final : State
  steps : Steps policy deployed final
  reaches : final.same manifest = true

def Step.describe {policy : Policy} {first second : State} : Step policy first second → String
  | .create entry .. => s!"create {entry.key.describe}"
  | .update entry .. => s!"update {entry.key.describe}"
  | .replace entry previous .. => s!"replace {entry.key.describe}: {"; ".intercalate (previous.changes entry)}"
  | .delete key .. => s!"delete {key.describe}"
  | .orphan key .. => s!"delete {key.describe}, keeping what it owns"
  | .await key .. => s!"wait for {key.describe}"

def Step.replaced {policy : Policy} {first second : State} : Step policy first second → Option Key
  | .replace entry .. => some entry.key
  | _ => none

def Step.removes {policy : Policy} {first second : State} : Step policy first second → Option Key
  | .replace entry .. => some entry.key
  | .delete key .. => some key
  | _ => none

def Steps.toList {policy : Policy} {first last : State} : Steps policy first last → List (Σ first second, Step policy first second)
  | .done => []
  | .step next rest => ⟨_, _, next⟩ :: rest.toList

def Plan.describe {policy : Policy} {deployed manifest : State} (plan : Plan policy deployed manifest) : List String :=
  plan.steps.toList.map fun ⟨_, _, step⟩ => step.describe

def Plan.replaced {policy : Policy} {deployed manifest : State} (plan : Plan policy deployed manifest) : List Key :=
  plan.steps.toList.filterMap fun ⟨_, _, step⟩ => step.replaced

def Plan.removed {policy : Policy} {deployed manifest : State} (plan : Plan policy deployed manifest) : List Key :=
  plan.steps.toList.filterMap fun ⟨_, _, step⟩ => step.removes

structure Progress (policy : Policy) (deployed : State) where
  current : State
  steps : Steps policy deployed current
  problems : List String := []
  covered : List Key := []

def Progress.push {policy : Policy} {deployed next : State} (progress : Progress policy deployed)
    (step : Step policy progress.current next) : Progress policy deployed :=
  ⟨next, progress.steps.snoc step, progress.problems, progress.covered⟩

def Progress.refuse {policy : Policy} {deployed : State} (progress : Progress policy deployed) (key : Key) (problem : String) :
    Progress policy deployed :=
  { progress with problems := progress.problems ++ [problem]
                  covered := progress.covered ++ (progress.current.cascade key).map (·.key) }

def describeLoss (lost : List Key) : String := s!"deletes {", ".intercalate (lost.map (·.describe))}"

def Progress.converge {policy : Policy} {deployed : State} (progress : Progress policy deployed) (entry : Entry) :
    Progress policy deployed :=
  match present : progress.current.lookup entry.key with
  | none => progress.push (.create entry present)
  | some previous =>
    if previous.json == entry.json then progress
    else if allowed : previous.changes entry = [] then progress.push (.update entry previous present allowed)
    else if safe : progress.current.lost entry.key policy = [] then progress.push (.replace entry previous present safe)
    else progress.refuse entry.key s!"{entry.key.describe} has to be replaced ({"; ".intercalate (previous.changes entry)}), \
      which {describeLoss (progress.current.lost entry.key policy)}"

def Progress.prune {policy : Policy} {deployed : State} (progress : Progress policy deployed) (key : Key) :
    Progress policy deployed :=
  if progress.covered.contains key then progress
  else if present : (progress.current.lookup key).isSome then
    if safe : progress.current.lost key policy = [] then progress.push (.delete key present safe)
    else progress.refuse key s!"removing {key.describe} {describeLoss (progress.current.lost key policy)}"
  else progress

def generate (policy : Policy) (deployed manifest : State) : Except (List String) (Plan policy deployed manifest) :=
  let converged := (manifest.filter (·.managed)).foldl Progress.converge ⟨deployed, .done, [], []⟩
  let pruned := (deployed.managed.filter fun key => (manifest.lookup key).isNone).foldl Progress.prune converged
  if !pruned.problems.isEmpty then .error pruned.problems
  else if reaches : pruned.current.same manifest = true then .ok ⟨pruned.current, pruned.steps, reaches⟩
  else .error <| match manifest.managed.filter fun key => (pruned.current.lookup key).isNone with
    | [] => ["the plan does not reach the manifest"]
    | gone => gone.map (s!"{·.describe} is still declared, but another removal deletes it")

end Togepi.Migration
