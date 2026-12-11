module

public import Togepi.Core.Object
public import Togepi.Core.Yaml
public import Togepi.Admission
public import Togepi.Core.PodSecurity
public import Togepi.Core.Cel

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

class Persistent {N : Type} (α : N → Type) where
  persistent : Bool

instance (priority := low) {α : N → Type} : Persistent α := ⟨false⟩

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

def LiveObject.identity (live : LiveObject) : LiveObject := { live with cluster := { live.cluster with contents := none } }

structure Read (α : Type) where
  reads : List LiveObject
  run : (LiveObject → Option Json) → Option α

@[irreducible] def Read.pure (value : α) : Read α := ⟨[], fun _ => some value⟩

@[irreducible] def Read.map (f : β → α) (read : Read β) : Read α := ⟨read.reads, fun lookup => f <$> read.run lookup⟩

@[irreducible] def Read.seq (f : Read (β → α)) (read : Unit → Read β) : Read α :=
  ⟨f.reads ++ (read ()).reads, fun lookup => f.run lookup <*> (read ()).run lookup⟩

instance : Applicative Read where
  pure := Read.pure
  map := Read.map
  seq := Read.seq

@[irreducible] def Read.select (choice : Read (β ⊕ α)) (handler : Read (β → α)) : Read α :=
  ⟨choice.reads ++ handler.reads, fun lookup => do
    match ← choice.run lookup with
    | .inr value => return value
    | .inl value => return (← handler.run lookup) value⟩

class Readable {N : Type} (α : N → Type) where
  Data : Type
  decode : Json → Option Data

@[irreducible] def Kubeconfig.read [Scope N] [Kind α] [Readable α] (cluster : Kubeconfig) (ref : Reference (N := N) α ns) :
    Read (Readable.Data α) :=
  let live : LiveObject := ⟨cluster, ref.id⟩
  ⟨[live], fun lookup => lookup live >>= Readable.decode (α := α)⟩

@[irreducible] def Kubeconfig.read? [Scope N] [Kind α] [Readable α] (cluster : Kubeconfig) (ref : Reference (N := N) α ns) :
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
  podSecurity : List (PodSecurity.Level × String) := []
  enforces : Option PodSecurity.Level := none
  problems : List String := []
  persistent : Bool := false
  transitions : Json → List String := fun _ => []
  prune : Option (Json → Except String Json) := none
  origin : Option String := none

def AnyObject.readyCheck? (o : AnyObject) : Option ReadyCheck := o.readiness <|> o.id.readiness?


instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] [PodSecurityChecks α]
    [Validations α] [Transitions α] [Origin α] [Persistent α] : CoeOut (Object (N := N) α ns l a) AnyObject :=
  ⟨fun o =>
    { id := o.id, json := toJson o, exclusiveClaims := ExclusiveClaims.exclusiveClaims o.body
      recreateOnChange := o.metadata.recreateOnChange, readiness := Readiness.readiness α
      persistent := Persistent.persistent α, transitions := (Transitions.violations o.metadata.name · o.body)
      prune := Transitions.prune α, origin := Origin.version α
      podSecurity := PodSecurityChecks.violations o.body, problems := (Validations.violations o.metadata.name o.body).map (s!"{o.id}: {·}") }⟩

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

def Kubeconfig.identity (cluster : Kubeconfig) : Kubeconfig := { cluster with contents := none }

def AnyObject.shape (o : AnyObject) : AnyObject :=
  { id := o.id, json := .null, exclusiveClaims := o.exclusiveClaims, declaredIn := o.declaredIn
    cluster := o.cluster.map (·.identity), podSecurity := o.podSecurity, enforces := o.enforces
    problems := o.problems }

def Bundle.podSecurityViolations (objects : List AnyObject) : List String :=
  objects.flatMap fun o => match o.id.ns with
    | none => []
    | some ns =>
      match (objects.find? fun n => n.id.isNamespace && n.id.name == ns && n.cluster == o.cluster).bind (·.enforces) with
      | none => []
      | some level => o.podSecurity.filterMap fun (required, message) =>
        if required.rank ≤ level.rank then some s!"{o.id}: {message} (namespace {ns} enforces {level.name})" else none

def Bundle.Consistent (objects : List AnyObject) : Prop :=
  (objects.map (·.key)).Nodup ∧ (objects.flatMap (·.claimKeys)).Nodup
    ∧ Bundle.undeclaredNamespaces objects = []
    ∧ (Bundle.declaredNamespaces objects).filter Namespace.builtin.contains = []
    ∧ objects.any (·.misplaced) = false
    ∧ (Bundle.unclustered objects).isEmpty = true
    ∧ Bundle.podSecurityViolations objects = []
    ∧ objects.flatMap (·.problems) = []

instance : Decidable (Bundle.Consistent objects) := by unfold Bundle.Consistent; infer_instance

def Bundle.Reachable (objects : List AnyObject) : Prop :=
  ∃ reach : Option Kubeconfig → Option Kubeconfig,
    objects.map (·.cluster) = objects.map fun o => reach (o.cluster.map (·.identity))

def Bundle.Valid (objects : List AnyObject) : Prop :=
  Bundle.Consistent (objects.map AnyObject.shape) ∧ Bundle.Reachable objects

def Bundle.reached (objects : List AnyObject) : List (Option String) :=
  (objects.filterMap (·.cluster)).eraseDups.flatMap fun k => [k.context, k.path, k.name, k.contents]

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
      s!"namespace {ns} is not declared{clusterSuffix cluster}: use namespaced \"{ns}\" ado …")
    ++ ((Bundle.declaredNamespaces objects).filter Namespace.builtin.contains).eraseDups.map
      (s!"namespace {·} is built in and can't be declared")
    ++ (objects.filter (·.misplaced)).map (fun o =>
      let place := (o.id.ns.map (s!"in namespace {·}")).getD "cluster-scoped"
      s!"{o.id} is {place} but declared in namespace {o.declaredIn.getD ""}")
    ++ (Bundle.unclustered objects).map (s!"{·.id} is outside every kubeconfig block, but other objects are in one")
    ++ Bundle.podSecurityViolations objects
    ++ objects.flatMap (·.problems)

open Lean Elab Tactic Meta

private meta unsafe def evalProblemsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

@[implemented_by evalProblemsUnsafe]
private meta opaque evalProblems (e : Expr) : MetaM (List String)

private meta unsafe def evalFieldsUnsafe (e : Expr) : MetaM (List (Option String)) :=
  evalExpr (List (Option String)) (mkApp (.const ``List [0]) (mkApp (.const ``Option [0]) (.const ``String []))) e

@[implemented_by evalFieldsUnsafe]
private meta opaque evalFields (e : Expr) : MetaM (List (Option String))

structure Bundle where
  objects : List AnyObject

instance : Append Bundle := ⟨fun a b => ⟨a.objects ++ b.objects⟩⟩

instance : ToJson Bundle where
  toJson b := toJson (b.objects.map (·.json))

structure Deferred where
  stage : Nat
  waits : List ObjectId
  cluster : Option Kubeconfig
  read : Read (List AnyObject × List Deferred)

def Deferred.expand (deferred : Deferred) (declared : List AnyObject × List Deferred) : List AnyObject × List Deferred :=
  let placeObject (o : AnyObject) : AnyObject :=
    { o with stage := o.stage + deferred.stage, dependsOn := (o.dependsOn ++ deferred.waits).eraseDups,
             cluster := o.cluster <|> deferred.cluster }
  let placeNested (nested : Deferred) : Deferred :=
    { nested with stage := nested.stage + deferred.stage, waits := nested.waits ++ deferred.waits,
                  cluster := nested.cluster <|> deferred.cluster }
  (declared.1.map placeObject, declared.2.map placeNested)

def Deferred.resolve (deferred : Deferred) (lookup : LiveObject → Option Json) : Option (List AnyObject × List Deferred) :=
  deferred.expand <$> deferred.read.run lookup

def Deferred.step (rest : List Deferred → List AnyObject) : Option (List AnyObject × List Deferred) → List AnyObject
  | some (objects, []) => objects
  | some (objects, nested) => objects ++ rest nested
  | none => []

def Deferred.resolveAll (lookup : LiveObject → Option Json) : Nat → List Deferred → List AnyObject
  | 0, _ => []
  | fuel + 1, deferred => deferred.flatMap fun d => Deferred.step (Deferred.resolveAll lookup fuel) (d.resolve lookup)

def Deferred.unresolved (lookup : LiveObject → Option Json) : Nat → List Deferred → List Deferred
  | 0, deferred => deferred
  | fuel + 1, deferred => deferred.flatMap fun d => match d.resolve lookup with
    | some (_, nested) => Deferred.unresolved lookup fuel nested
    | none => [d]

def Manifest.Valid (objects : List AnyObject) (deferred : List Deferred) : Prop :=
  ∀ lookup fuel, Bundle.Valid (objects ++ Deferred.resolveAll lookup fuel deferred)

theorem Manifest.Valid.static (valid : Bundle.Valid objects) : Manifest.Valid objects [] := by
  intro lookup fuel
  cases fuel <;> simpa [Deferred.resolveAll] using valid

private meta unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

@[implemented_by evalStringsUnsafe]
private meta opaque evalStrings (e : Expr) : MetaM (List String)

meta def readLeaf (read : Expr) : Bool :=
  read.isAppOf ``Kubeconfig.read || read.isAppOf ``Kubeconfig.read?

meta partial def closed (unknown : FVarId → Bool) (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  unless e.hasAnyFVar unknown do return some e
  let reduced ← whnf e
  unless reduced.hasAnyFVar unknown do return some reduced
  let .const name _ := reduced.getAppFn | return none
  unless (← getEnv).isConstructor name do return none
  let mut arguments := #[]
  for argument in reduced.getAppArgs do
    let some argument ← closed unknown argument | return none
    arguments := arguments.push argument
  return some (mkAppN reduced.getAppFn arguments)

meta def describeRead (leaf : Expr) : MetaM String := do
  let reads ← mkAppM ``List.map #[.const ``LiveObject.identity [], ← mkAppM ``Read.reads #[leaf]]
  let some reads ← withTransparency .all (closed (fun _ => true) reads) | return "a read"
  let described ← evalStrings (← mkAppM ``List.map #[← mkAppOptM ``toString #[some (.const ``LiveObject []), none], reads])
  return ", ".intercalate described

meta partial def closedShape (unknowns : Array (Expr × Expr)) (e : Expr) : MetaM Expr := do
  let mentions (e : Expr) := unknowns.filter fun (value, _) => e.containsFVar value.fvarId!
  let e ← instantiateMVars e
  if (mentions e).isEmpty then return e
  let reduced ← whnf e
  if (mentions reduced).isEmpty then return reduced
  let stuck {α : Type} : MetaM α := do
    let sources ← (mentions reduced).toList.mapM (describeRead ·.2)
    throwError "an object's id, namespace or cluster depends on what is read from {", ".intercalate sources.eraseDups}"
  let .const name _ := reduced.getAppFn | stuck
  unless (← getEnv).isConstructor name do stuck (α := Unit)
  return mkAppN reduced.getAppFn (← reduced.getAppArgs.mapM (closedShape unknowns))

meta partial def listElements (list : Expr) : MetaM (List Expr) := do
  let list ← whnf list
  match list.getAppFn.constName? with
  | some ``List.cons => return list.getAppArgs[1]! :: (← listElements list.getAppArgs[2]!)
  | some ``List.nil => return []
  | _ => throwError "togepi can't enumerate the reads of this manifest at compile time:{indentExpr list}"

meta def isLeafRun (e : Expr) : Bool := e.isAppOfArity ``Read.run 3 && readLeaf e.appFn!.appArg!

meta partial def runForm (lookup read : Expr) : MetaM Expr := do
  let read ← whnf read
  if readLeaf read then return ← mkAppM ``Read.run #[read, lookup]
  let arguments := read.getAppArgs
  match read.getAppFn.constName? with
  | some ``Read.pure => mkAppM ``Option.some #[arguments.back!]
  | some ``Read.map => mkAppM ``Functor.map #[arguments[arguments.size - 2]!, ← runForm lookup arguments.back!]
  | some ``Read.seq => mkAppM ``Seq.seq #[← runForm lookup arguments[arguments.size - 2]!,
      .lam `_ (.const ``Unit []) (← runForm lookup (mkApp arguments.back! (.const ``Unit.unit [])).headBeta) .default]
  | _ => throwError "togepi can't check this read at compile time:{indentExpr read}"

meta def objectsNil : Expr := mkApp (.const ``List.nil [0]) (.const ``AnyObject [])

meta def unfoldLevel (lookup fuel list : Expr) : MetaM Expr := do
  let rest := mkApp2 (.const ``Deferred.resolveAll []) lookup fuel
  (← listElements list).foldrM (init := objectsNil) fun deferred tail => do
    let resolved ← mkAppM ``Functor.map #[mkApp (.const ``Deferred.expand []) deferred,
      ← runForm lookup (← mkAppM ``Deferred.read #[deferred])]
    mkAppM ``HAppend.hAppend #[mkApp2 (.const ``Deferred.step []) rest resolved, tail]

meta def reduceSteps (objects : Expr) : MetaM Expr :=
  Meta.transform objects (post := fun e => do
    unless e.isAppOfArity ``Deferred.step 2 do return .continue
    let resolved ← whnf e.appArg!
    if resolved.isAppOf ``Option.none then return .done objectsNil
    unless resolved.isAppOf ``Option.some do throwError "togepi can't check this read at compile time:{indentExpr e.appArg!}"
    let pair ← whnf resolved.appArg!
    let declared := pair.appFn!.appArg!
    let nested := pair.appArg!
    if (← whnf nested).isAppOf ``List.nil then return .done declared
    return .done (← mkAppM ``HAppend.hAppend #[declared, mkApp e.appFn!.appArg! nested]))

structure Reached where
  key : List (Option String)
  cluster : Expr
  contents : Expr

meta def Reached.ofFields : List (Option String) → List Reached
  | context :: path :: name :: contents :: rest =>
    ⟨[context, path, name], mkAppN (.const ``Kubeconfig.mk []) #[toExpr context, toExpr path, toExpr name, toExpr contents],
      toExpr contents⟩ :: Reached.ofFields rest
  | _ => []

meta def reachedIn (objects : Expr) : MetaM (List Reached) := do
  (← listElements objects).filterMapM fun o => do
    let cluster ← whnf (mkApp (.const ``AnyObject.cluster []) o)
    unless cluster.isAppOf ``Option.some do return none
    let cluster ← whnf cluster.appArg!
    let fields := cluster.getAppArgs
    let some identity ← closed (fun _ => true) (← mkListLit (← mkAppM ``Option #[.const ``String []]) fields[:3].toArray.toList)
      | throwError "togepi can't tell which cluster this is at compile time:{indentExpr cluster}"
    return some ⟨← evalFields identity, cluster, fields[3]!⟩

meta def mergeReached (all : List Reached) : MetaM (List Reached) :=
  all.foldlM (init := []) fun merged entry => do
    match merged.find? (·.key == entry.key) with
    | none => return merged ++ [entry]
    | some existing =>
      unless ← isDefEq existing.contents entry.contents do
        let name := (entry.key[2]?.join <|> entry.key[0]?.join).getD "current context"
        throwError "cluster {name} is reached through more than one kubeconfig"
      return merged

meta def reachProof (objects : Expr) (entries : List Reached) : MetaM Expr := do
  let kubeconfig := mkApp (.const ``Option [0]) (.const ``Kubeconfig [])
  let reach ← withLocalDeclD `cluster kubeconfig fun cluster => do
    let body ← entries.foldrM (init := cluster) fun entry rest => do
      let key ← mkAppM ``Option.some #[mkAppN (.const ``Kubeconfig.mk []) (entry.cluster.getAppArgs[:3].toArray.push
        (mkApp (.const ``Option.none [0]) (.const ``String [])))]
      mkAppM ``ite #[← mkEq cluster key, ← mkAppM ``Option.some #[entry.cluster], rest]
    mkLambdaFVars #[cluster] body
  let some (.app (.app (.const ``Exists _) type) predicate) ← unfoldDefinition? (mkApp (.const ``Bundle.Reachable []) objects)
    | throwError "unexpected reachability statement"
  let .app (.app (.app (.const ``Eq _) listType) clusters) _ := (mkApp predicate reach).headBeta
    | throwError "unexpected reachability statement"
  return mkAppN (.const ``Exists.intro [1]) #[type, predicate, reach, mkApp2 (.const ``Eq.refl [1]) listType clusters]

structure Proving where
  static : Expr
  lint : Bool
  reached : List Reached

meta def Proving.goal (proving : Proving) (objects : Expr) : MetaM Expr := do
  return mkApp (.const ``Bundle.Valid []) (← mkAppM ``HAppend.hAppend #[proving.static, objects])

meta def Proving.finish (proving : Proving) (unknowns : Array (Expr × Expr)) (objects : Expr) (top : Bool) : MetaM Expr := do
  let shapes ← closedShape unknowns (← mkAppM ``List.map #[.const ``AnyObject.shape [], objects])
  if proving.lint then
    let all ← mkAppM ``List.append #[← mkAppM ``List.map #[.const ``AnyObject.shape [], proving.static], shapes]
    let problems ← evalProblems (mkApp (.const ``Bundle.problems []) all)
    unless problems.isEmpty do
      throwError "invalid bundle{if top then "" else " once its reads resolve"}:\n{String.intercalate "\n" problems}"
  let all ← mkAppM ``HAppend.hAppend #[proving.static, objects]
  let entries ← mergeReached (← if proving.lint then (proving.reached ++ ·) <$> reachedIn objects else reachedIn all)
  let consistent := mkApp (.const ``Bundle.Consistent []) (← mkAppM ``List.map #[.const ``AnyObject.shape [], all])
  return mkAppN (.const ``And.intro []) #[consistent, mkApp (.const ``Bundle.Reachable []) all,
    ← mkDecideProof consistent, ← reachProof all entries]

meta def Proving.caseOption (proving : Proving) (objects major valueType : Expr)
    (branch : Expr → Option Expr → MetaM Expr) : MetaM Expr := do
  let substitute (value : Expr) := objects.replace fun e => if e == major then some value else none
  let motive ← withLocalDeclD `outcome (mkApp (.const ``Option [0]) valueType) fun outcome => do
    mkLambdaFVars #[outcome] (← proving.goal (substitute outcome))
  let absent ← branch (substitute (mkApp (.const ``Option.none [0]) valueType)) none
  let present ← withLocalDeclD `value valueType fun value => do
    mkLambdaFVars #[value] (← branch (substitute (mkApp2 (.const ``Option.some [0]) valueType value)) (some value))
  return mkAppN (.const ``Option.casesOn [0, 0]) #[valueType, motive, major, absent, present]

meta partial def Proving.split (proving : Proving) (unknowns : Array (Expr × Expr)) (objects : Expr)
    (k : Array (Expr × Expr) → Expr → MetaM Expr) : MetaM Expr := do
  let some run := objects.find? isLeafRun | k unknowns objects
  let leaf := run.appFn!.appArg!
  let .app _ valueType ← whnf (← inferType run) | throwError "unexpected read type"
  proving.caseOption objects run valueType fun objects value => do
    let some value := value | proving.split unknowns objects k
    let .app (.const ``Option _) inner ← whnf valueType | proving.split (unknowns.push (value, leaf)) objects k
    proving.caseOption objects value inner fun objects present => do
      proving.split ((present.map (unknowns.push ⟨·, leaf⟩)).getD unknowns) objects k

meta partial def Proving.level (proving : Proving) (lookup : Expr) (unknowns : Array (Expr × Expr)) (objects : Expr)
    (top : Bool) : MetaM Expr := do
  let some node := objects.find? (·.isAppOfArity ``Deferred.resolveAll 3) | proving.finish unknowns objects top
  let fuel := node.appFn!.appArg!
  let nodes (replacement : Expr → MetaM Expr) := Meta.transform objects (post := fun e => do
    if e.isAppOfArity ``Deferred.resolveAll 3 then return .done (← replacement e.appArg!) else return .continue)
  let motive ← mkLambdaFVars #[fuel] (← proving.goal objects)
  let exhausted ← proving.finish unknowns (← nodes fun _ => pure objectsNil) top
  let next ← withLocalDeclD `fuel (.const ``Nat []) fun next => do
    let unfolded ← nodes (unfoldLevel lookup next)
    mkLambdaFVars #[next] (← proving.split unknowns unfolded fun unknowns objects => do
      proving.level lookup unknowns (← reduceSteps objects) false)
  return mkAppN (.const ``Nat.casesOn [0]) #[motive, fuel, exhausted, next]

elab "valid_manifest" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasSyntheticSorry then return ← admitGoal (← getMainGoal)
  let static := target.appFn!.appArg!
  let deferred := target.appArg!
  let lint := !(static.hasFVar || static.hasMVar || deferred.hasFVar || deferred.hasMVar)
  let reached ← if lint then Reached.ofFields <$> evalFields (mkApp (.const ``Bundle.reached []) static) else pure []
  let proving : Proving := ⟨static, lint, reached⟩
  let proof ← if (← listElements deferred).isEmpty then
      mkAppM ``Manifest.Valid.static #[← proving.finish #[] objectsNil true]
    else
      let lookupType ← mkArrow (.const ``LiveObject []) (mkApp (.const ``Option [0]) (.const ``Lean.Json []))
      withLocalDeclD `lookup lookupType fun lookup => withLocalDeclD `fuel (.const ``Nat []) fun fuel => do
        let objects := mkApp3 (.const ``Deferred.resolveAll []) lookup fuel deferred
        mkLambdaFVars #[lookup, fuel] (← proving.level lookup #[] objects true)
  (← getMainGoal).assign proof
  replaceMainGoal []

structure Manifest where
  bundle : Bundle
  deferred : List Deferred := []
  acknowledged : List ObjectId := []
  valid : Manifest.Valid bundle.objects deferred := by valid_manifest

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
