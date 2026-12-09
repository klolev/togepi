module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson)

namespace Togepi

structure NamespaceSpec (_ : Unit)

instance : Kind NamespaceSpec := ⟨⟨"", "v1", "Namespace"⟩⟩
instance : ToJson (NamespaceSpec ()) := ⟨fun _ => Json.mkObj []⟩

def Namespace.object (ns : Namespace) (labels : StringMap := {}) (podSecurity : Option PodSecurity := none) :
    Object NamespaceSpec () :=
  { metadata := { name := ns, labels := ((podSecurity.map PodSecurity.labels).getD {}).union labels }, body := {} }

def Namespace.declaration (ns : Namespace) (labels : StringMap) (podSecurity : Option PodSecurity) : AnyObject :=
  let raw := labels.keys.filter (·.startsWith "pod-security.kubernetes.io/")
  { (Namespace.object ns labels podSecurity : AnyObject) with
    enforces := podSecurity.map (·.enforce)
    problems := if raw.isEmpty then [] else
      [s!"namespace {ns}: set Pod Security with podSecurity := …, not with labels: {", ".intercalate raw}"] }

end Togepi
