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

def Manifest.of (builder : Builder Unit) (valid : Bundle.Valid builder.bundle.objects := by valid_bundle) :
    Manifest :=
  ⟨builder.bundle, valid⟩

end Togepi
