module

public import Togepi.K8s.Storage.V1.StorageClass

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

inductive AccessMode
  | readWriteOnce
  | readOnlyMany
  | readWriteMany
  | readWriteOncePod
  deriving DecidableEq, Repr

instance : ToJson AccessMode where
  toJson
    | .readWriteOnce => "ReadWriteOnce"
    | .readOnlyMany => "ReadOnlyMany"
    | .readWriteMany => "ReadWriteMany"
    | .readWriteOncePod => "ReadWriteOncePod"

def AccessMode.exclusive : AccessMode → Bool
  | .readWriteOnce | .readWriteOncePod => true
  | .readOnlyMany | .readWriteMany => false

structure ClaimSpec where
  storage : String
  accessModes : List AccessMode := [.readWriteOnce]
  storageClass : Option (Reference StorageClass ()) := none

def ClaimSpec.exclusive (s : ClaimSpec) : Bool := s.accessModes.all (·.exclusive)

instance : ToJson ClaimSpec where
  toJson s := compactObject
    [ ("accessModes", toJson s.accessModes)
    , ("resources", Json.mkObj [("requests", Json.mkObj [("storage", toJson s.storage)])])
    , ("storageClassName", toJson (s.storageClass.map (·.name))) ]

structure PersistentVolumeClaim (ns : Namespace) extends ClaimSpec

instance : Kind PersistentVolumeClaim := ⟨⟨"", "v1", "PersistentVolumeClaim"⟩⟩

instance : Persistent PersistentVolumeClaim := ⟨true⟩
instance : ExclusiveClaims PersistentVolumeClaim where
  exclusive := (·.exclusive)

instance : Validations PersistentVolumeClaim := ⟨fun _ claim => Quantity.problems "spec.resources.requests.storage" claim.storage⟩

instance : ToJson (PersistentVolumeClaim ns) := ⟨fun c => Json.mkObj [("spec", toJson c.toClaimSpec)]⟩

def PersistentVolumeClaim.ids (ns : Namespace) (names : List String) : List ObjectId :=
  names.map (⟨Kind.gvk PersistentVolumeClaim, ·, some ns⟩)

end Togepi
