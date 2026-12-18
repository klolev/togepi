import Togepi
open Lean (Json ToJson toJson FromJson fromJson? JsonNumber)
open Togepi

namespace Tests.Generated.Machine

def version : String := "v1.0.0"

/-- apiVersion is the API version of the resource. -/
inductive VolumeConfigApiVersion where
  | v1alpha1

instance : ToJson VolumeConfigApiVersion where
  toJson
    | .v1alpha1 => Json.str "v1alpha1"

instance : FromJson VolumeConfigApiVersion where
  fromJson?
    | .str "v1alpha1" => pure .v1alpha1
    | _ => .error "expected one of v1alpha1"

instance : ToString VolumeConfigApiVersion where
  toString
    | .v1alpha1 => "v1alpha1"

/-- kind is the kind of the resource. -/
inductive VolumeConfigKind where
  | VolumeConfig

instance : ToJson VolumeConfigKind where
  toJson
    | .VolumeConfig => Json.str "VolumeConfig"

instance : FromJson VolumeConfigKind where
  fromJson?
    | .str "VolumeConfig" => pure .VolumeConfig
    | _ => .error "expected one of VolumeConfig"

instance : ToString VolumeConfigKind where
  toString
    | .VolumeConfig => "VolumeConfig"

structure VolumeConfigProvisioning where
  grow : Option Bool := none
  maxSize : Option String := none

instance : ToJson VolumeConfigProvisioning where
  toJson value := compactObject [("grow", toJson value.grow), ("maxSize", toJson value.maxSize)]

instance : FromJson VolumeConfigProvisioning where
  fromJson? json := return { grow := ← Decode.optional json "grow", maxSize := ← Decode.optional json "maxSize" }

structure VolumeConfig where
  /-- apiVersion is the API version of the resource. -/
  apiVersion : VolumeConfigApiVersion := .v1alpha1
  /-- kind is the kind of the resource. -/
  kind : VolumeConfigKind := .VolumeConfig
  /-- Name of the volume. -/
  name : String
  provisioning : Option VolumeConfigProvisioning := none

instance : ToJson VolumeConfig where
  toJson value := compactObject [("apiVersion", toJson value.apiVersion), ("kind", toJson value.kind), ("name", toJson value.name), ("provisioning", toJson value.provisioning)]

instance : FromJson VolumeConfig where
  fromJson? json := return { apiVersion := ← Decode.required json "apiVersion", kind := ← Decode.required json "kind", name := ← Decode.required json "name", provisioning := ← Decode.optional json "provisioning" }

inductive MachineConfigRole where
  | controlplane
  | worker

instance : ToJson MachineConfigRole where
  toJson
    | .controlplane => Json.str "controlplane"
    | .worker => Json.str "worker"

instance : FromJson MachineConfigRole where
  fromJson?
    | .str "controlplane" => pure .controlplane
    | .str "worker" => pure .worker
    | _ => .error "expected one of controlplane, worker"

instance : ToString MachineConfigRole where
  toString
    | .controlplane => "controlplane"
    | .worker => "worker"

structure MachineConfig where
  nodeLabels : KeyMap String := {}
  role : Option MachineConfigRole := none
  version : VolumeConfigApiVersion := .v1alpha1

instance : ToJson MachineConfig where
  toJson value := compactObject [("nodeLabels", value.nodeLabels.toJsonWith toJson), ("role", toJson value.role), ("version", toJson value.version)]

instance : FromJson MachineConfig where
  fromJson? json := return { nodeLabels := ← Decode.withDefault json "nodeLabels" {}, role := ← Decode.optional json "role", version := ← Decode.required json "version" }

end Tests.Generated.Machine
