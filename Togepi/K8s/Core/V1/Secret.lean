module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure Secret (K : Type) (ns : Namespace) where
  data : K
  binaryData : KeyMap ByteArray := {}
  type : String := "Opaque"

instance : Kind (Secret K) := ⟨⟨"", "v1", "Secret"⟩⟩
instance [Keys K] : HasKeys (Secret K) := ⟨K⟩

instance [ToJson K] : ToJson (Secret K ns) where
  toJson s := compactObject
    [ ("type", toJson s.type), ("stringData", toJson s.data)
    , ("data", s.binaryData.toJsonWith (toJson ∘ base64)) ]

def Value.secret [Keys K] (value : Value K ns) (_stored : Keys.sensitive K = true := by decide) : Reference (Secret K) ns :=
  .existing value.name

end Togepi
