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

structure Ready where
  objects : List ObjectId
  everything : Bool := false

instance : Append Ready := ⟨fun a b => ⟨a.objects ++ b.objects, a.everything || b.everything⟩⟩

abbrev Builder := StateM Declarations

def Namespaced (α : Type) : Type := Namespace → Builder α

instance : Monad Namespaced := inferInstanceAs (Monad (ReaderT Namespace Builder))

def Builder.emit (objects : List AnyObject) : Builder Unit :=
  modify fun d => { d with objects := d.objects ++ objects.map fun o =>
    { o with stage := o.stage + d.stage, dependsOn := (o.dependsOn ++ d.waits).eraseDups } }

def Builder.bundle (builder : Builder Unit) : Bundle := ⟨(builder.run {}).2.objects⟩

def Builder.defer (read : Read (Builder Unit)) : Builder Unit :=
  modify fun d => { d with deferred := d.deferred ++ [{ stage := d.stage, waits := d.waits, read := (·.bundle.objects) <$> read }] }

instance : CoeOut (Read (Builder Unit)) (Builder Unit) := ⟨Builder.defer⟩

def Bundle.of (builder : Builder Unit) : Bundle := builder.bundle

def Builder.handle (objects : List AnyObject) : Builder Ready := do
  Builder.emit objects
  return { objects := objects.map (·.id) }

instance : CoeOut Bundle (Builder Ready) := ⟨(Builder.handle ·.objects)⟩

instance : Coe (Builder Ready) (Builder Unit) := ⟨Functor.discard⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut (Object (N := N) α ns l a) (Builder Ready) := ⟨(Builder.handle [·])⟩

instance : Coe Bundle (Builder Unit) := ⟨(Builder.emit ·.objects)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut (Object (N := N) α ns l a) (Builder Unit) := ⟨(Builder.emit [·])⟩

def Builder.emitIn (ns : Namespace) (objects : List AnyObject) : Builder Unit :=
  Builder.emit (objects.map fun o => { o with declaredIn := o.declaredIn <|> some ns })

instance [Kind α] [∀ ns, ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut ((ns : Namespace) → Object α ns l a) (Namespaced Unit) := ⟨fun f ns => Builder.emitIn ns [f ns]⟩

instance : Coe (Namespace → Bundle) (Namespaced Unit) := ⟨fun f ns => Builder.emitIn ns (f ns).objects⟩

instance [Kind α] [∀ ns, ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut ((ns : Namespace) → Object α ns l a) (Namespaced Ready) :=
  ⟨fun f ns => do Builder.emitIn ns [f ns]; return { objects := [(f ns).id] }⟩

instance : CoeOut (Namespace → Bundle) (Namespaced Ready) :=
  ⟨fun f ns => do Builder.emitIn ns (f ns).objects; return { objects := (f ns).objects.map (·.id) }⟩

instance : Coe (Namespaced Ready) (Namespaced Unit) := ⟨fun body ns => discard (body ns)⟩

def namespaced (ns : Namespace) (body : Namespaced Unit) : Builder Unit := do
  unless Namespace.builtin.contains ns do Builder.emit [Namespace.object ns]
  let waits := (← get).waits
  body ns
  modify ({ · with waits })

structure Fleet (α : Type) where
  builder : Builder α

instance : Monad Fleet where
  pure value := ⟨pure value⟩
  bind fleet next := ⟨fleet.builder >>= (next · |>.builder)⟩

instance : Coe (Builder Unit) (Fleet Unit) := ⟨Fleet.mk⟩

instance : Coe (Builder Ready) (Fleet Ready) := ⟨Fleet.mk⟩

instance : Coe Bundle (Fleet Unit) := ⟨(⟨Builder.emit ·.objects⟩)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut (Object (N := N) α ns l a) (Fleet Unit) := ⟨(⟨Builder.emit [·]⟩)⟩

instance : CoeOut Bundle (Fleet Ready) := ⟨(⟨Builder.handle ·.objects⟩)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] [Readiness α] :
    CoeOut (Object (N := N) α ns l a) (Fleet Ready) := ⟨(⟨Builder.handle [·]⟩)⟩

class AwaitReady (m : Type → Type) where
  barrier : m Unit
  waitFor : Ready → m Unit

instance : AwaitReady Builder where
  barrier := modify fun d => { d with stage := d.stage + 1 }
  waitFor ready := modify fun d => { d with waits := (d.waits ++ ready.objects).eraseDups }

instance : AwaitReady Namespaced := ⟨fun _ => AwaitReady.barrier, fun ready _ => AwaitReady.waitFor ready⟩
instance : AwaitReady Fleet := ⟨⟨AwaitReady.barrier⟩, fun ready => ⟨AwaitReady.waitFor ready⟩⟩

def awaitReady [AwaitReady m] (ready : Ready := { objects := [], everything := true }) : m Unit :=
  if ready.everything then AwaitReady.barrier else AwaitReady.waitFor ready

instance : CoeOut (Read (Fleet Unit)) (Fleet Unit) := ⟨fun read => ⟨Builder.defer ((·.builder) <$> read)⟩⟩

def kubeconfig (cluster : Kubeconfig) (body : Builder Unit) : Fleet Unit :=
  let declared : Declarations := (body.run {}).2
  let place (objects : List AnyObject) : List AnyObject := objects.map ({ · with cluster := some cluster })
  ⟨do
    Builder.emit (place declared.objects)
    modify fun (d : Declarations) => { d with deferred := d.deferred ++ declared.deferred.map fun (deferred : Deferred) =>
      { deferred with stage := deferred.stage + d.stage, waits := deferred.waits ++ d.waits, read := place <$> deferred.read } }⟩

def Manifest.of (fleet : Fleet Unit) (valid : Bundle.Valid fleet.builder.bundle.objects := by valid_bundle)
    (checked : Deferred.Checked fleet.builder.bundle.objects (fleet.builder.run {}).2.deferred := by valid_reads) :
    Manifest :=
  ⟨fleet.builder.bundle, (fleet.builder.run {}).2.deferred, valid, checked⟩

end Togepi
