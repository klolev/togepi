module

public import Togepi.K8s.Core.V1.Namespace

@[expose] public section

open Lean (ToJson)

namespace Togepi

structure Declarations where
  objects : List AnyObject := []
  stage : Nat := 0
  waits : List ObjectId := []
  deferred : List Deferred := []
  clusters : List ClusterNode := []
  platforms : List Platform := []

structure Builder (α : Type) where
  state : StateM Declarations α

instance : Applicative Builder where
  pure value := ⟨pure value⟩
  seq f value := ⟨f.state <*> (value ()).state⟩

def Builder.modify (f : Declarations → Declarations) : Builder Unit := ⟨_root_.modify f⟩

def Builder.declarations (builder : Builder Unit) : Declarations := (builder.state.run {}).2

def Builder.emit (objects : List AnyObject) : Builder Unit :=
  Builder.modify fun d => { d with objects := d.objects ++ objects.map fun o =>
    { o with stage := o.stage + d.stage, dependsOn := (o.dependsOn ++ d.waits).eraseDups } }

def Builder.bundle (builder : Builder Unit) : Bundle := ⟨builder.declarations.objects⟩

def Bundle.of (builder : Builder Unit) : Bundle := builder.bundle

def Builder.defer (read : Read (Builder Unit)) : Builder Unit :=
  Builder.modify fun d =>
    { d with deferred := d.deferred ++
      [{ stage := d.stage, waits := d.waits, cluster := none, read := (fun body =>
        (body.declarations.objects.map fun o => { o with problems := [], unproven := o.unproven ++ o.problems }, body.declarations.deferred)) <$> read }] }

def Builder.waitFor (objects : List ObjectId) : Builder Unit :=
  Builder.modify fun d => { d with waits := (d.waits ++ objects).eraseDups }

instance : Coe Bundle (Builder Unit) := ⟨(Builder.emit ·.objects)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] [PodSecurityChecks α] [Validations α] [Transitions α] [Origin α] :
    CoeOut (Object (N := N) α ns l a) (Builder Unit) := ⟨(Builder.emit [·])⟩

def Builder.emitIn (ns : Namespace) (objects : List AnyObject) : Builder Unit :=
  Builder.emit (objects.map fun o => { o with declaredIn := o.declaredIn <|> some ns })

def Namespaced (α : Type) : Type := Namespace → Builder α

instance : Applicative Namespaced where
  pure value := fun _ => pure value
  seq f value := fun ns => f ns <*> value () ns

instance [Kind α] [∀ ns, ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] [PodSecurityChecks α] [Validations α] [Transitions α] [Origin α] :
    CoeOut ((ns : Namespace) → Object α ns l a) (Namespaced Unit) := ⟨fun f ns => Builder.emitIn ns [f ns]⟩

instance : Coe (Namespace → Bundle) (Namespaced Unit) := ⟨fun f ns => Builder.emitIn ns (f ns).objects⟩

def namespaced (ns : Namespace) (body : Namespaced Unit) (podSecurity : Option PodSecurity := none)
    (labels : StringMap := {}) : Builder Unit := ⟨do
  unless Namespace.builtin.contains ns do (Builder.emit [Namespace.declaration ns labels podSecurity]).state
  let waits := (← get).waits
  (body ns).state
  modify ({ · with waits })⟩

structure Fleet (α : Type) where
  builder : Builder α

instance : Applicative Fleet where
  pure value := ⟨pure value⟩
  seq f value := ⟨f.builder <*> (value ()).builder⟩

instance : Coe (Builder Unit) (Fleet Unit) := ⟨Fleet.mk⟩

instance : Coe Bundle (Fleet Unit) := ⟨(⟨Builder.emit ·.objects⟩)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] [PodSecurityChecks α] [Validations α] [Transitions α] [Origin α] :
    CoeOut (Object (N := N) α ns l a) (Fleet Unit) := ⟨(⟨Builder.emit [·]⟩)⟩

class Handle (c : Type) where
  ready : c → List ObjectId

instance : Handle Bundle := ⟨(·.objects.map (·.id))⟩

instance [Scope N] [Kind α] : Handle (Object (N := N) α ns l a) := ⟨([·.id])⟩

instance : Handle (Builder Unit) := ⟨(·.declarations.objects.map (·.id))⟩

instance : Handle (Fleet Unit) := ⟨(Handle.ready ·.builder)⟩

class NamespacedHandle (c : Type) where
  ready : Namespace → c → List ObjectId

instance [Handle c] : NamespacedHandle c := ⟨fun _ => Handle.ready⟩

instance : NamespacedHandle (Namespace → Bundle) := ⟨fun ns f => Handle.ready (f ns)⟩

instance [Kind α] : NamespacedHandle ((ns : Namespace) → Object α ns l a) := ⟨fun ns f => [(f ns).id]⟩

instance : NamespacedHandle (Namespaced Unit) := ⟨fun ns body => Handle.ready (body ns)⟩

instance [Keys K] : Handle (Value K ns) := ⟨([·.id])⟩
instance [Keys K] : NamespacedHandle ((ns : Namespace) → Value K ns) := ⟨fun ns value => [(value ns).id]⟩
instance : Handle (List ObjectId) := ⟨fun ids => ids⟩

def Value.output [Handle c] (producer : c) (name : String) : Value K ns := ⟨name, .output (Handle.ready producer)⟩

def Value.declaration [Keys K] (value : Value K ns) : AnyObject :=
  match value.source with
  | .fixed data => { id := value.id, json := value.object data }
  | .input => { id := value.id, json := .null, external := some { cluster := none, id := value.id, fields := Keys.fields K } }
  | .output producers =>
    { id := value.id, json := .null, external := some { cluster := none, id := value.id, producers := some producers, fields := Keys.fields K } }

instance [Keys K] : CoeOut (Value K ns) (Builder Unit) := ⟨fun value => Builder.emit [value.declaration]⟩
instance [Keys K] : CoeOut ((ns : Namespace) → Value K ns) (Namespaced Unit) := ⟨fun value ns => Builder.emitIn ns [(value ns).declaration]⟩

structure Everything where

class AwaitReady (c : Type) (m : Type → Type) where
  awaitReady : c → m Unit

def Builder.barrier : Builder Unit := Builder.modify fun d => { d with stage := d.stage + 1 }

instance : AwaitReady Everything Builder := ⟨fun _ => Builder.barrier⟩
instance [Handle c] : AwaitReady c Builder := ⟨(Builder.waitFor <| Handle.ready ·)⟩
instance : AwaitReady Everything Namespaced := ⟨fun _ _ => Builder.barrier⟩
instance [NamespacedHandle c] : AwaitReady c Namespaced := ⟨fun c ns => Builder.waitFor (NamespacedHandle.ready ns c)⟩
instance : AwaitReady Everything Fleet := ⟨fun _ => ⟨Builder.barrier⟩⟩
instance [Handle c] : AwaitReady c Fleet := ⟨fun c => ⟨Builder.waitFor (Handle.ready c)⟩⟩

def awaitReady [AwaitReady c m] (component : c := by exact Everything.mk) : m Unit := AwaitReady.awaitReady component

instance : Defer Read Builder := ⟨Builder.defer⟩
instance : Defer Ambient Namespaced := ⟨fun read ns => Builder.defer ((· ns) <$> read ns)⟩
instance : Defer Read Fleet := ⟨fun read => ⟨Builder.defer ((·.builder) <$> read)⟩⟩

def cluster (target : Cluster) (body : Builder Unit) (via : Connection := .supplied) : Builder Unit :=
  let declared := body.declarations
  Builder.emit (declared.objects.map fun o => { o with cluster := o.cluster <|> some target }) *> Builder.modify fun d =>
    { d with
      deferred := d.deferred ++ declared.deferred.map fun deferred =>
        { deferred with stage := deferred.stage + d.stage, waits := deferred.waits ++ d.waits
                        cluster := deferred.cluster <|> some target }
      clusters := d.clusters ++ { name := target.name, connection := via } :: declared.clusters.map fun node =>
        { node with parent := node.parent <|> some target.name }
      platforms := d.platforms ++ declared.platforms }

/-- Declares a platform; the clusters declared in `body` are reached through it. -/
def platform (target : Platform) (body : Builder Unit) : Builder Unit :=
  let declared := body.declarations
  Builder.emit declared.objects *> Builder.modify fun d =>
    { d with
      deferred := d.deferred ++ declared.deferred.map fun deferred =>
        { deferred with stage := deferred.stage + d.stage, waits := deferred.waits ++ d.waits }
      clusters := d.clusters ++ declared.clusters.map fun node =>
        if node.parent.isNone && node.connection == .supplied then { node with connection := .platform target.name } else node
      platforms := d.platforms ++ target :: declared.platforms }

def Manifest.of (fleet : Fleet Unit)
    (valid : Manifest.Valid fleet.builder.declarations.clusters fleet.builder.bundle.objects
      fleet.builder.declarations.deferred := by valid_manifest)
    (distinctPlatforms : Platform.duplicates (fleet.builder.declarations.platforms.map (·.name)) = [] := by
      names_absent "platforms are declared more than once")
    (acknowledged : List ObjectId := []) : Manifest :=
  ⟨fleet.builder.bundle, fleet.builder.declarations.deferred, fleet.builder.declarations.clusters,
    fleet.builder.declarations.platforms, acknowledged, valid, distinctPlatforms⟩

end Togepi
