module

public import Togepi.Core.Read
public import Togepi.Core.Platform
public import Togepi.Core.Check
public import Togepi.Core.Question
public import Togepi.Core.Yaml
public import Togepi.Admission
public import Togepi.Core.PodSecurity
public import Togepi.Core.Cel
public import Togepi.Immutable

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

class ExclusiveClaims {N : Type} (α : N → Type) where
  exclusiveClaims {ns : N} : α ns → List ObjectId := fun _ => []
  exclusive {ns : N} : α ns → Bool := fun _ => false
  uses {ns : N} : α ns → List ObjectId := fun _ => []

instance (priority := low) {α : N → Type} : ExclusiveClaims α := {}

inductive ReadyCheck
  | condition (name : String)
  | jsonPath (path value : String)
  | rollout
  | complete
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

instance : ToString Kubeconfig where
  toString k := k.name.getD (k.context.getD "current context" ++ (k.path.map (s!" of {·}")).getD "")

structure Chart where
  name : String
  release : String
  values : Json
  releaseNamespace : Namespace
  lookup : Bool
  render : Array Json → Except Stop (List Json)

instance : BEq Chart where
  beq first second := first.name == second.name && first.release == second.release && first.values == second.values
    && first.releaseNamespace == second.releaseNamespace

structure AnyObject where
  id : ObjectId
  json : Json
  exclusiveClaims : List ObjectId := []
  exclusive : Bool := false
  mounts : List ObjectId := []
  declaredIn : Option Namespace := none
  recreateOnChange : Bool := false
  cluster : Option Cluster := none
  stage : Nat := 0
  readiness : Option ReadyCheck := none
  dependsOn : List ObjectId := []
  chart : Option Chart := none
  podSecurity : List (PodSecurity.Level × String) := []
  enforces : Option PodSecurity.Level := none
  problems : List String := []
  transitions : Json → List String := fun _ => []
  prune : Option (Json → Except String Json) := none
  origin : Option String := none
  rendered : Bool := false
  external : Option External := none
  uses : List ObjectId := []
  restartOnChange : Bool := true
  unproven : List String := []

def AnyObject.readyCheck? (o : AnyObject) : Option ReadyCheck := o.readiness <|> o.id.readiness?

def ObjectId.isJob (id : ObjectId) : Bool := id.gvk.group == "batch" && id.gvk.kind == "Job"

def AnyObject.recreates (o : AnyObject) : Bool := o.recreateOnChange || o.id.isJob


instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] [PodSecurityChecks α]
    [Validations α] [Transitions α] [Origin α] : CoeOut (Object (N := N) α ns l a) AnyObject :=
  ⟨fun o =>
    { id := o.id, json := toJson o, exclusiveClaims := ExclusiveClaims.exclusiveClaims o.body, exclusive := ExclusiveClaims.exclusive o.body
      uses := ExclusiveClaims.uses o.body, restartOnChange := o.metadata.restartOnChange
      recreateOnChange := o.metadata.recreateOnChange, readiness := Readiness.readiness α
      transitions := (Transitions.violations o.metadata.name · o.body)
      prune := Transitions.prune α, origin := Origin.version α
      podSecurity := PodSecurityChecks.violations o.body, problems := (Validations.violations o.metadata.name o.body).map (s!"{o.id}: {·}") }⟩

def AnyObject.key (o : AnyObject) : Option String × ObjectId := (o.cluster.map (·.name), o.id)

def AnyObject.claims (o : AnyObject) (objects : List AnyObject) : List ObjectId :=
  o.exclusiveClaims ++ o.mounts.filter fun id => objects.any fun claim => claim.exclusive && claim.id == id && claim.cluster == o.cluster

def AnyObject.claimKeys (objects : List AnyObject) (o : AnyObject) : List (Option String × ObjectId) :=
  (o.claims objects).map (o.cluster.map (·.name), ·)

def AnyObject.misplaced (o : AnyObject) : Bool := o.declaredIn.isSome && o.declaredIn != o.id.ns

def Bundle.clusters (objects : List AnyObject) : List (Option Cluster) := (objects.map (·.cluster)).eraseDups

def Bundle.declaredNamespaces (objects : List AnyObject) : List Namespace :=
  (objects.filter (·.id.isNamespace)).map (·.id.name)

def Bundle.undeclaredNamespaces (objects : List AnyObject) : List (Option Cluster × Namespace) :=
  (Bundle.clusters objects).flatMap fun cluster =>
    let members := objects.filter (·.cluster == cluster)
    let declared := Namespace.builtin ++ Bundle.declaredNamespaces members
    ((members.filterMap (·.id.ns)).filter (!declared.contains ·)).eraseDups.map (cluster, ·)

def Bundle.unclustered (objects : List AnyObject) : List AnyObject :=
  if objects.any (·.cluster.isSome) then objects.filter (·.cluster.isNone) else []

def Bundle.clusterProblems (clusters : List ClusterNode) (objects : List AnyObject) : List String :=
  let nodes := clusters.eraseDups
  ((nodes.map (·.name)).filter fun name => nodes.countP (·.name == name) > 1).eraseDups.map
    (s!"cluster {·} is declared in more than one place or with different connections")
  ++ ((objects.filterMap (·.cluster)).eraseDups.filter fun cluster => !nodes.any (·.name == cluster.name)).map
    (s!"cluster {·} is only declared after a read: move the read inside its cluster block")
  ++ (nodes.filter fun node => node.parent.isNone && node.connection matches .stored ..).map
    (s!"cluster {·.name} reads its kubeconfig from a Secret, so it has to be nested in the cluster holding that Secret")

def AnyObject.shape (o : AnyObject) : AnyObject :=
  { id := o.id, json := .null, exclusiveClaims := o.exclusiveClaims, exclusive := o.exclusive, mounts := o.mounts, declaredIn := o.declaredIn
    cluster := o.cluster, podSecurity := o.podSecurity, enforces := o.enforces, problems := o.problems, uses := o.uses }

deriving instance Lean.ToExpr for GVK
deriving instance Lean.ToExpr for ObjectId
deriving instance Lean.ToExpr for Cluster
deriving instance Lean.ToExpr for PodSecurity.Level

structure Outline where
  id : ObjectId
  exclusiveClaims : List ObjectId
  exclusive : Bool
  mounts : List ObjectId
  declaredIn : Option Namespace
  cluster : Option Cluster
  podSecurity : List (PodSecurity.Level × String)
  enforces : Option PodSecurity.Level
  problems : List String
  uses : List ObjectId
  deriving DecidableEq, Lean.ToExpr

def AnyObject.outline (o : AnyObject) : Outline :=
  ⟨o.id, o.exclusiveClaims, o.exclusive, o.mounts, o.declaredIn, o.cluster, o.podSecurity, o.enforces, o.problems, o.uses⟩

def Outline.object (outline : Outline) : AnyObject :=
  { id := outline.id, json := .null, exclusiveClaims := outline.exclusiveClaims, exclusive := outline.exclusive, mounts := outline.mounts, declaredIn := outline.declaredIn
    cluster := outline.cluster, podSecurity := outline.podSecurity, enforces := outline.enforces, problems := outline.problems, uses := outline.uses }

def Bundle.podSecurityViolations (objects : List AnyObject) : List String :=
  objects.flatMap fun o => match o.id.ns with
    | none => []
    | some ns =>
      match (objects.find? fun n => n.id.isNamespace && n.id.name == ns && n.cluster == o.cluster).bind (·.enforces) with
      | none => []
      | some level => o.podSecurity.filterMap fun (required, message) =>
        if required.rank ≤ level.rank then some s!"{o.id}: {message} (namespace {ns} enforces {level.name})" else none

def Bundle.undeclaredValues (objects : List AnyObject) : List (AnyObject × ObjectId) :=
  objects.flatMap fun o => (o.uses.filter fun id => !objects.any fun other => other.id == id && other.cluster == o.cluster).map (o, ·)

def Bundle.Consistent (clusters : List ClusterNode) (objects : List AnyObject) : Prop :=
  (objects.map (·.key)).Nodup ∧ (objects.flatMap (·.claimKeys objects)).Nodup
    ∧ Bundle.undeclaredNamespaces objects = []
    ∧ (Bundle.declaredNamespaces objects).filter Namespace.builtin.contains = []
    ∧ objects.any (·.misplaced) = false
    ∧ (Bundle.unclustered objects).isEmpty = true
    ∧ Bundle.clusterProblems clusters objects = []
    ∧ Bundle.podSecurityViolations objects = []
    ∧ objects.flatMap (·.problems) = []
    ∧ (Bundle.undeclaredValues objects).isEmpty = true

instance : Decidable (Bundle.Consistent clusters objects) := by unfold Bundle.Consistent; infer_instance

def Bundle.Valid (clusters : List ClusterNode) (objects : List AnyObject) : Prop :=
  Bundle.Consistent clusters (objects.map AnyObject.shape)

def clusterSuffix : Option String → String
  | none => ""
  | some cluster => s!" in {cluster}"

def Bundle.problems (clusters : List ClusterNode) (objects : List AnyObject) : List String :=
  let keys := objects.map (·.key)
  let claims := objects.flatMap (·.claimKeys objects)
  let duplicate : Option String × ObjectId → String
    | (cluster, id) => (if id.isNamespace then s!"namespace {id.name} is declared more than once"
        else s!"duplicate object {id}") ++ clusterSuffix cluster
  let claimProblem : Option String × ObjectId → String
    | (cluster, claim) =>
      let users := objects.filter (fun o => o.cluster.map (·.name) == cluster && (o.claims objects).contains claim)
      let workloads := String.intercalate ", " (users.map (toString ·.id))
      s!"ReadWriteOnce claim {claim}{clusterSuffix cluster} is mounted by more than one {if users.length > 1 then "workload" else "pod"}: {workloads}"
  (keys.filter fun k => keys.count k > 1).eraseDups.map duplicate
    ++ (claims.filter fun c => claims.count c > 1).eraseDups.map claimProblem
    ++ (Bundle.undeclaredNamespaces objects).map (fun (cluster, ns) =>
      s!"namespace {ns} is not declared{clusterSuffix (cluster.map (·.name))}: use namespaced \"{ns}\" ado …")
    ++ ((Bundle.declaredNamespaces objects).filter Namespace.builtin.contains).eraseDups.map
      (s!"namespace {·} is built in and can't be declared")
    ++ (objects.filter (·.misplaced)).map (fun o =>
      let place := (o.id.ns.map (s!"in namespace {·}")).getD "cluster-scoped"
      s!"{o.id} is {place} but declared in namespace {o.declaredIn.getD ""}")
    ++ (Bundle.unclustered objects).map (s!"{·.id} is outside every cluster block, but other objects are in one")
    ++ Bundle.clusterProblems clusters objects
    ++ Bundle.podSecurityViolations objects
    ++ objects.flatMap (·.problems)
    ++ (Bundle.undeclaredValues objects).map (fun (o, id) => s!"{o.id} uses {id}, but nothing in the manifest declares it: add its value as a line")

structure RenderedOutlines where
  outlines : Lean.Expr
  problems : List String

def Bundle.renderedOutlines (clusters : List ClusterNode) (objects : List AnyObject) : Option RenderedOutlines :=
  if !objects.any (·.rendered) then none else
    let outlines := objects.map AnyObject.outline
    some ⟨Lean.toExpr outlines, Bundle.problems clusters (outlines.map Outline.object)⟩

open Lean Elab Tactic Meta

private meta unsafe def evalProblemsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

@[implemented_by evalProblemsUnsafe]
private meta opaque evalProblems (e : Expr) : MetaM (List String)

structure Bundle where
  objects : List AnyObject

instance : Append Bundle := ⟨fun a b => ⟨a.objects ++ b.objects⟩⟩

instance : ToJson Bundle where
  toJson b := toJson (b.objects.map (·.json))

structure Deferred where
  stage : Nat
  waits : List ObjectId
  cluster : Option Cluster
  read : Read (List AnyObject × List Deferred)

def Deferred.expand (deferred : Deferred) (declared : List AnyObject × List Deferred) : List AnyObject × List Deferred :=
  let placeObject (o : AnyObject) : AnyObject :=
    { o with stage := o.stage + deferred.stage, dependsOn := (o.dependsOn ++ deferred.waits).eraseDups,
             cluster := o.cluster <|> deferred.cluster }
  let placeNested (nested : Deferred) : Deferred :=
    { nested with stage := nested.stage + deferred.stage, waits := nested.waits ++ deferred.waits,
                  cluster := nested.cluster <|> deferred.cluster }
  (declared.1.map placeObject, declared.2.map placeNested)

def LiveObject.within (cluster : Option Cluster) (live : LiveObject) : LiveObject :=
  { live with cluster := live.cluster <|> cluster }

def Deferred.resolve (deferred : Deferred) (lookup : LiveObject → Option Json) : Option (List AnyObject × List Deferred) :=
  deferred.expand <$> deferred.read.run fun live => lookup (live.within deferred.cluster)

def Deferred.externals (deferred : Deferred) : List External := deferred.read.externals.map (·.within deferred.cluster)

def Deferred.samples (second : External → Bool) : Nat → List Deferred → List AnyObject × List External
  | 0, _ => ([], [])
  | fuel + 1, deferred => deferred.foldl (init := ([], [])) fun (objects, externals) d =>
    let sample (live : LiveObject) := (d.externals.find? (·.toLiveObject == live)).map fun external => external.sample (second external)
    let (found, nested) := (d.resolve sample).getD ([], [])
    let (deeper, further) := Deferred.samples second fuel nested
    (objects ++ found ++ deeper, externals ++ d.externals ++ further)

def sampleDepth : Nat := 64

/-- Inputs can change at any time, so they can't decide anything that needs a migration to change. -/
def Deferred.migrating (deferred : List Deferred) : List String :=
  let (first, externals) := Deferred.samples (fun _ => false) sampleDepth deferred
  (externals.filter (·.producers.isNone)).flatMap fun input =>
    let (second, _) := Deferred.samples (·.toLiveObject == input.toLiveObject) sampleDepth deferred
    second.flatMap fun o => match first.find? (·.key == o.key) with
      | none => []
      | some other =>
        let changes := Immutable.changes o.id other.json o.json
        if changes.isEmpty || (Immutable.changes o.id o.json other.json).isEmpty then [] else
          [s!"{o.id} uses the input {input.toLiveObject} for {", ".intercalate changes}, which can't change without replacing it: use a fixed value"]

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

def Manifest.Valid (clusters : List ClusterNode) (objects : List AnyObject) (deferred : List Deferred) : Prop :=
  ∀ lookup fuel, Bundle.Valid clusters (objects ++ Deferred.resolveAll lookup fuel deferred)

theorem Manifest.Valid.static (valid : Bundle.Valid clusters objects) : Manifest.Valid clusters objects [] := by
  intro lookup fuel
  cases fuel <;> simpa [Deferred.resolveAll] using valid

theorem Manifest.Valid.ofOutlines {outlines : List Outline} (same : objects.map AnyObject.outline = outlines)
    (valid : Manifest.Valid clusters (outlines.map Outline.object) deferred) : Manifest.Valid clusters objects deferred := by
  have shapes : objects.map AnyObject.shape = (outlines.map Outline.object).map AnyObject.shape := by
    rw [← same, List.map_map, List.map_map]; rfl
  intro lookup fuel
  simpa [Bundle.Valid, shapes] using valid lookup fuel

private meta unsafe def evalOutlinesUnsafe (e : Expr) : MetaM (Option RenderedOutlines) :=
  evalExpr (Option RenderedOutlines) (mkApp (.const ``Option [0]) (.const ``RenderedOutlines [])) e

@[implemented_by evalOutlinesUnsafe]
private meta opaque evalOutlines (e : Expr) : MetaM (Option RenderedOutlines)

private meta unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (.const ``List [0]) (.const ``String [])) e

@[implemented_by evalStringsUnsafe]
private meta opaque evalStrings (e : Expr) : MetaM (List String)

meta def readLeaf (read : Expr) : Bool :=
  read.isAppOf ``Value.fetch || read.isAppOf ``Value.fetch?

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
  let some reads ← withTransparency .all (closed (fun _ => true) (← mkAppM ``Read.reads #[leaf])) | return "a read"
  let described ← evalStrings (← mkAppM ``List.map #[← mkAppOptM ``toString #[some (.const ``LiveObject []), none], reads])
  return ", ".intercalate described

meta partial def closedShape (unknowns : Array (Expr × Expr)) (e : Expr) : MetaM Expr := do
  let mentions (e : Expr) := unknowns.filter fun (value, _) => e.containsFVar value.fvarId!
  let e ← instantiateMVars e
  if (mentions e).isEmpty then return e
  let reduced ← whnf e
  if (mentions reduced).isEmpty then return reduced
  let stuck {α : Type} : MetaM α := do
    let sources ← (mentions reduced).toList.mapM fun (value, leaf) => do
      if value == leaf then return s!"{← ppExpr value}" else return s!"what is read from {← describeRead leaf}"
    let source := ", ".intercalate sources.eraseDups
    let uses (scope : Name) := [e, reduced].any fun e => (e.find? (·.constName?.any scope.isPrefixOf)).isSome
    if uses `Togepi.Helm then throwError "a chart's values depend on {source}"
    if uses `Togepi.Rendered then
      throwError "the variables of a dependency depend on {source}, so its objects can't be checked: use uncheckedBundle"
    throwError "an object's id, namespace or cluster depends on {source}"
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
    let lookup ← withLocalDeclD `live (.const ``LiveObject []) fun live => do
      mkLambdaFVars #[live] (mkApp lookup (← mkAppM ``LiveObject.within #[← mkAppM ``Deferred.cluster #[deferred], live]))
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

structure Proving where
  clusters : Expr
  static : Expr
  lint : Bool

meta def Proving.goal (proving : Proving) (objects : Expr) : MetaM Expr := do
  return mkApp2 (.const ``Bundle.Valid []) proving.clusters (← mkAppM ``HAppend.hAppend #[proving.static, objects])

meta def refuse (problems : List String) (when : String := "") : MetaM Unit :=
  unless problems.isEmpty do throwError "invalid bundle{when}:\n{String.intercalate "\n" problems}"

meta def Proving.finish (proving : Proving) (unknowns : Array (Expr × Expr)) (objects : Expr) (top : Bool) : MetaM Expr := do
  let shapes ← closedShape unknowns (← mkAppM ``List.map #[.const ``AnyObject.shape [], objects])
  if proving.lint then
    let all ← mkAppM ``List.append #[← mkAppM ``List.map #[.const ``AnyObject.shape [], proving.static], shapes]
    let problems ← evalProblems (mkApp2 (.const ``Bundle.problems []) proving.clusters all)
    let found ← (← listElements (← mkAppM ``List.map #[.const ``AnyObject.unproven [], objects])).flatMapM fun problems => do
      try evalProblems (← closedShape unknowns problems) catch _ => return []
    refuse (problems ++ found) (if top then "" else " once its reads resolve")
  let all ← mkAppM ``HAppend.hAppend #[proving.static, objects]
  mkDecideProof (mkApp2 (.const ``Bundle.Consistent []) proving.clusters (← mkAppM ``List.map #[.const ``AnyObject.shape [], all]))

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

meta def provenValid (clusters static deferred : Expr) (lint : Bool) : MetaM Expr := do
  let proving : Proving := ⟨clusters, static, lint⟩
  if (← listElements deferred).isEmpty then mkAppM ``Manifest.Valid.static #[← proving.finish #[] objectsNil true] else
  let lookupType ← mkArrow (.const ``LiveObject []) (mkApp (.const ``Option [0]) (.const ``Lean.Json []))
  withLocalDeclD `lookup lookupType fun lookup => withLocalDeclD `fuel (.const ``Nat []) fun fuel => do
    let objects := mkApp3 (.const ``Deferred.resolveAll []) lookup fuel deferred
    mkLambdaFVars #[lookup, fuel] (← proving.level lookup #[] objects true)

elab "valid_manifest" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasSyntheticSorry then return ← admitGoal (← getMainGoal)
  let clusters := target.appFn!.appFn!.appArg!
  let static := target.appFn!.appArg!
  let deferred := target.appArg!
  let known (e : Expr) := !(e.hasFVar || e.hasMVar)
  let lint := known clusters && known static && known deferred
  let outlines ← if known static && known clusters then
      evalOutlines (mkApp2 (.const ``Bundle.renderedOutlines []) clusters static)
    else pure none
  let parameters := (collectFVars {} static).fvarIds.map fun id => (Expr.fvar id, Expr.fvar id)
  if !parameters.isEmpty && (← listElements deferred).isEmpty then
    let shapes ← mkAppM ``List.map #[.const ``AnyObject.shape [], static]
    let decided ← mkDecide (mkApp2 (.const ``Bundle.Consistent []) clusters shapes)
    unless (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) decided)).isConstOf ``Bool.true do
      discard <| closedShape parameters shapes
  if lint && !(← listElements deferred).isEmpty then refuse (← evalProblems (mkApp (.const ``Deferred.migrating []) deferred))
  let proof ← match outlines with
    | none => provenValid clusters static deferred lint
    | some ⟨outlines, problems⟩ => do
      refuse problems
      let same ← mkFreshExprMVar (← mkEq (← mkAppM ``List.map #[.const ``AnyObject.outline [], static]) outlines)
      setGoals (same.mvarId! :: (← getGoals))
      let objects ← mkAppM ``List.map #[.const ``Outline.object [], outlines]
      let valid ← provenValid clusters objects deferred (lint && !(← listElements deferred).isEmpty)
      evalTactic (← `(tactic| native_decide))
      mkAppM ``Manifest.Valid.ofOutlines #[same, valid]
  (← getMainGoal).assign proof
  replaceMainGoal []

structure Manifest where
  bundle : Bundle
  deferred : List Deferred := []
  clusters : List ClusterNode := []
  platforms : List Platform := []
  acknowledged : List ObjectId := []
  valid : Manifest.Valid clusters bundle.objects deferred := by valid_manifest
  distinctPlatforms : Platform.duplicates (platforms.map (·.name)) = [] := by
    names_absent "platforms are declared more than once"

instance : ToJson Manifest where
  toJson m := toJson m.bundle

def ObjectId.applyPhase (id : ObjectId) : Nat := installPhase id.gvk.kind

def Bundle.ordered (objects : List AnyObject) : List AnyObject :=
  objects.mergeSort fun a b => a.stage < b.stage || (a.stage == b.stage && a.id.applyPhase ≤ b.id.applyPhase)

end Togepi
