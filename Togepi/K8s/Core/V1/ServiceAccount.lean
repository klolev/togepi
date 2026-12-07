module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson)

namespace Togepi

structure ServiceAccount (ns : Namespace)

instance : Kind ServiceAccount := ⟨⟨"", "v1", "ServiceAccount"⟩⟩
instance : ToJson (ServiceAccount ns) := ⟨fun _ => Json.mkObj []⟩

end Togepi
