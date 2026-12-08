module

public import Togepi.K8s.Core.V1.Namespace

@[expose] public section

open Lean (ToJson)

namespace Togepi

abbrev Builder := StateM (List AnyObject)

def Namespaced (α : Type) : Type := Namespace → Builder α

instance : Monad Namespaced := inferInstanceAs (Monad (ReaderT Namespace Builder))

def Builder.emit (objects : List AnyObject) : Builder Unit := modify (· ++ objects)

def Builder.bundle (builder : Builder Unit) : Bundle := ⟨(builder.run []).2⟩

instance : Coe Bundle (Builder Unit) := ⟨(Builder.emit ·.objects)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] :
    CoeOut (Object (N := N) α ns l a) (Builder Unit) := ⟨(Builder.emit [·])⟩

def Builder.emitIn (ns : Namespace) (objects : List AnyObject) : Builder Unit :=
  Builder.emit (objects.map fun o => { o with declaredIn := o.declaredIn <|> some ns })

instance [Kind α] [∀ ns, ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] :
    CoeOut ((ns : Namespace) → Object α ns l a) (Namespaced Unit) := ⟨fun f ns => Builder.emitIn ns [f ns]⟩

instance : Coe (Namespace → Bundle) (Namespaced Unit) := ⟨fun f ns => Builder.emitIn ns (f ns).objects⟩

def namespaced (ns : Namespace) (body : Namespaced Unit) : Builder Unit := do
  unless Namespace.builtin.contains ns do Builder.emit [Namespace.object ns]
  body ns

structure Fleet (α : Type) where
  builder : Builder α

instance : Monad Fleet where
  pure value := ⟨pure value⟩
  bind fleet next := ⟨fleet.builder >>= (next · |>.builder)⟩

instance : Coe (Builder Unit) (Fleet Unit) := ⟨Fleet.mk⟩

instance : Coe Bundle (Fleet Unit) := ⟨(⟨Builder.emit ·.objects⟩)⟩

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] [ExclusiveClaims α] :
    CoeOut (Object (N := N) α ns l a) (Fleet Unit) := ⟨(⟨Builder.emit [·]⟩)⟩

def kubeconfig (cluster : Kubeconfig) (body : Builder Unit) : Fleet Unit :=
  ⟨Builder.emit (body.bundle.objects.map ({ · with cluster := some cluster }))⟩

def Manifest.of (fleet : Fleet Unit) (valid : Bundle.Valid fleet.builder.bundle.objects := by valid_bundle) :
    Manifest :=
  ⟨fleet.builder.bundle, valid⟩

end Togepi
