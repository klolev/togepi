module

public import Togepi.Core.Kind
public import Lean.Data.Json

@[expose] public section

open Lean (Json)

namespace Togepi.Immutable

def field (json : Json) : List String → Json
  | [] => json
  | name :: rest => field (json.getObjValD name) rest

def without (json : Json) (fields : List String) : Json :=
  match json with
  | .obj entries => .obj (fields.foldl (fun entries name => entries.erase name) entries)
  | other => other

def suffixes : List (String × Nat) :=
  [("Ki", 2 ^ 10), ("Mi", 2 ^ 20), ("Gi", 2 ^ 30), ("Ti", 2 ^ 40), ("Pi", 2 ^ 50), ("Ei", 2 ^ 60),
   ("k", 10 ^ 3), ("M", 10 ^ 6), ("G", 10 ^ 9), ("T", 10 ^ 12), ("P", 10 ^ 15), ("E", 10 ^ 18), ("", 1)]

def quantity (text : String) : Option Nat := do
  let (suffix, multiplier) ← suffixes.find? fun (suffix, _) => text.endsWith suffix
  let number := (text.dropEnd suffix.length).toString
  let (whole, fraction) := match number.splitOn "." with
    | [whole, fraction] => (whole, fraction)
    | _ => (number, "")
  let digits ← (whole ++ fraction).toNat?
  return digits * multiplier / 10 ^ fraction.length

def storage (claim : Json) : Option Nat :=
  match field claim ["spec", "resources", "requests", "storage"] with
  | .str text => quantity text
  | .num number => if number.exponent == 0 then some number.mantissa.toNat else none
  | _ => none

def images (spec : Json) : Json :=
  ["containers", "initContainers"].foldl (init := spec) fun spec list =>
    match spec.getObjValD list with
    | .arr containers => spec.setObjVal! list (.arr (containers.map (without · ["image"])))
    | _ => spec

def changes (id : ObjectId) (old new : Json) : List String :=
  let changed (path : List String) := if field old path != field new path then [".".intercalate path] else []
  let spec (mutable : List String) :=
    if without (field old ["spec"]) mutable != without (field new ["spec"]) mutable then
      [s!"spec (only {", ".intercalate mutable} can change)"] else []
  let sealed (fields : List String) :=
    if field old ["immutable"] == true then fields.flatMap (changed [·]) else []
  match id.gvk.group, id.gvk.kind with
  | "apps", "Deployment" | "apps", "ReplicaSet" | "apps", "DaemonSet" => changed ["spec", "selector"]
  | "apps", "StatefulSet" =>
    spec ["replicas", "ordinals", "template", "updateStrategy", "revisionHistoryLimit",
      "persistentVolumeClaimRetentionPolicy", "minReadySeconds"]
  | "batch", "Job" => changed ["spec", "selector"] ++ changed ["spec", "template"]
  | "", "Service" => changed ["spec", "clusterIP"]
  | "", "PersistentVolumeClaim" =>
    spec ["resources", "volumeAttributesClassName"] ++ match storage old, storage new with
      | some before, some after => if after < before then ["spec.resources.requests.storage (it can only grow)"] else []
      | _, _ => []
  | "", "ConfigMap" => sealed ["data", "binaryData", "immutable"]
  | "", "Secret" => changed ["type"] ++ sealed ["data", "stringData", "immutable"]
  | "", "Pod" =>
    if without (images (field old ["spec"])) ["activeDeadlineSeconds", "tolerations", "terminationGracePeriodSeconds"]
      != without (images (field new ["spec"])) ["activeDeadlineSeconds", "tolerations", "terminationGracePeriodSeconds"]
    then ["spec (only images, activeDeadlineSeconds, tolerations and terminationGracePeriodSeconds can change)"] else []
  | "rbac.authorization.k8s.io", "RoleBinding" | "rbac.authorization.k8s.io", "ClusterRoleBinding" => changed ["roleRef"]
  | "storage.k8s.io", "StorageClass" =>
    ["provisioner", "parameters", "reclaimPolicy", "volumeBindingMode"].flatMap (changed [·])
  | "apiextensions.k8s.io", "CustomResourceDefinition" => changed ["spec", "scope"]
  | _, _ => []

end Togepi.Immutable
