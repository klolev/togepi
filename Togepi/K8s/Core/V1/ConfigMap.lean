module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure ConfigMap (K : Type) (ns : Namespace) where
  data : K
  binaryData : KeyMap ByteArray := {}

instance : Kind (ConfigMap K) := ⟨⟨"", "v1", "ConfigMap"⟩⟩
instance [Keys K] : HasKeys (ConfigMap K) := ⟨K⟩

instance [ToJson K] : ToJson (ConfigMap K ns) where
  toJson c := compactObject [("data", toJson c.data), ("binaryData", c.binaryData.toJsonWith (toJson ∘ base64))]

instance [Keys K] : Validations (ConfigMap K) := ⟨fun _ _ =>
  if Keys.sensitive K then ["it holds a sensitive field, so it has to be a Secret"] else []⟩

def Value.configMap [Keys K] (value : Value K ns) (_stored : Keys.sensitive K = false := by decide) : Reference (ConfigMap K) ns :=
  .existing value.name

end Togepi
