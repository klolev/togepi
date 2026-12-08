module

public import Lean.Data.Json

@[expose] public section

namespace Togepi

abbrev Namespace := String

def Namespace.default : Namespace := "default"
def Namespace.kubeSystem : Namespace := "kube-system"
def Namespace.builtin : List Namespace := [Namespace.default, Namespace.kubeSystem]

structure GVK where
  group : String
  version : String
  kind : String
  deriving Repr, DecidableEq

def GVK.apiVersion (g : GVK) : String :=
  if g.group.isEmpty then g.version else s!"{g.group}/{g.version}"

structure ObjectId where
  gvk : GVK
  name : String
  ns : Option Namespace
  deriving Repr, DecidableEq

def ObjectId.isNamespace (id : ObjectId) : Bool := id.gvk.group == "" && id.gvk.kind == "Namespace"

instance : ToString ObjectId where
  toString i := s!"{i.gvk.kind} {(i.ns.map (· ++ "/")).getD ""}{i.name}"

class Scope (N : Type) where
  namespace? : N → Option Namespace

instance : Scope Namespace := ⟨some⟩
instance : Scope Unit := ⟨fun _ => none⟩

class Kind {N : Type} (α : N → Type) where
  gvk : GVK

end Togepi
