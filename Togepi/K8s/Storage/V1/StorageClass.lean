module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

inductive ReclaimPolicy
  | delete
  | retain
  deriving DecidableEq, Repr

instance : ToJson ReclaimPolicy where
  toJson
    | .delete => "Delete"
    | .retain => "Retain"

inductive VolumeBindingMode
  | immediate
  | waitForFirstConsumer
  deriving DecidableEq, Repr

instance : ToJson VolumeBindingMode where
  toJson
    | .immediate => "Immediate"
    | .waitForFirstConsumer => "WaitForFirstConsumer"

structure StorageClass (_ : Unit) where
  provisioner : String
  parameters : StringMap := {}
  reclaimPolicy : Option ReclaimPolicy := none
  volumeBindingMode : Option VolumeBindingMode := none
  allowVolumeExpansion : Option Bool := none
  mountOptions : List String := []

instance : Kind StorageClass := ⟨⟨"storage.k8s.io", "v1", "StorageClass"⟩⟩

instance : ToJson (StorageClass ()) where
  toJson s := compactObject
    [ ("provisioner", toJson s.provisioner)
    , ("parameters", s.parameters.toJsonWith toJson)
    , ("reclaimPolicy", toJson s.reclaimPolicy), ("volumeBindingMode", toJson s.volumeBindingMode)
    , ("allowVolumeExpansion", toJson s.allowVolumeExpansion), ("mountOptions", toJson s.mountOptions) ]

end Togepi
