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

def Cluster.fromSecret [Keys K] (name : String) (cluster : Cluster) (key : KeyRef (Secret K) ns)
    (createdBy : Option ObjectId := none) : Cluster :=
  { name, connection := .secret cluster.name ns key.name (Keys.name key.key) createdBy }

instance [Keys K] : Readable (Secret K) where
  Data := K
  decode secret := do
    let .ok (.obj data) := secret.getObjVal? "data" | Keys.ofList []
    let pairs ← data.toList.mapM fun (key, value) => do
      let bytes ← base64Decode (← value.getStr?.toOption)
      return (key, ← String.fromUTF8? bytes)
    Keys.ofList pairs

instance [ToJson K] : ToJson (Secret K ns) where
  toJson s := compactObject
    [ ("type", toJson s.type), ("stringData", toJson s.data)
    , ("data", s.binaryData.toJsonWith (toJson ∘ base64)) ]

end Togepi
