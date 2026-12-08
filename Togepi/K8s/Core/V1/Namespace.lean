module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson)

namespace Togepi

structure NamespaceSpec (_ : Unit)

instance : Kind NamespaceSpec := ⟨⟨"", "v1", "Namespace"⟩⟩
instance : ToJson (NamespaceSpec ()) := ⟨fun _ => Json.mkObj []⟩

def Namespace.object (ns : Namespace) (labels : StringMap := {}) : Object NamespaceSpec () :=
  { metadata := { name := ns, labels }, body := {} }

end Togepi
