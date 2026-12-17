import Tests.Fixtures
open Lean Togepi

namespace Tests.Read

structure CsiKeys where
  userID : String
  userKey : Sensitive String
  deriving Keys

structure Access where
  value : Sensitive String
  deriving Keys

def mgmt : Cluster := "mgmt"

def rookNode : Value CsiKeys "rook-ceph" := .output ([] : List ObjectId) "rook-csi-rbd-node"
def tenantAccess : Value Access "tenants" := .output ([] : List ObjectId) "tenant-a-kubeconfig"
def tenantA : Cluster := "tenant-a"
def tenantConnection : Connection := .secret (tenantAccess.key .value)

#guard tenantConnection == .stored "tenants" "tenant-a-kubeconfig" "value"

def secretJson (pairs : List (String × String)) : Json :=
  Json.mkObj [("kind", "Secret"), ("data", Json.mkObj (pairs.map fun (key, value) => (key, toJson (base64 value.toUTF8))))]

def live (present : List (ObjectId × Json)) (object : LiveObject) : Option Json :=
  (present.find? (·.1 == object.id)).map (·.2)

def mirrored (keys : CsiKeys) : Object (Secret CsiKeys) "kube-system" :=
  { metadata.name := "rook-csi-rbd-node", body.data := keys }

def tenant : Fleet Unit := ado
  cluster mgmt ado
    namespaced "tenants" (config "capi")
    cluster tenantA (via := tenantConnection) ado
      let node ← mgmt.read rookNode
      mirrored node

def manifest : Manifest := .of tenant

#guard manifest.bundle.objects.length == 2
#guard (manifest.deferred.flatMap (·.read.reads)).map toString == ["Secret rook-ceph/rook-csi-rbd-node in mgmt"]
#guard manifest.clusters == [{ name := "mgmt" }, { name := "tenant-a", parent := some "mgmt", connection := tenantConnection }]

def resolved (present : List (ObjectId × Json)) : Option (List AnyObject) :=
  manifest.deferred.head?.bind (·.resolve (live present) |>.map (·.1))

#guard (resolved []).isNone
#guard (resolved [(rookNode.id, secretJson [("userID", "csi")])]).isNone

def complete : List (ObjectId × Json) :=
  [(tenantAccess.id, secretJson [("value", "apiVersion: v1")]), (rookNode.id, secretJson [("userID", "csi"), ("userKey", "k3y")])]

#guard (resolved complete).any fun objects => objects.map (·.cluster) == [some tenantA]
#guard (resolved complete).any fun objects => objects.map (·.json.getObjValD "stringData" |>.compress) ==
  ["{\"userID\":\"csi\",\"userKey\":\"k3y\"}"]

def optional : Read String := ado
  let node ← mgmt.read? rookNode
  return match node with
    | some keys => keys.userID
    | none => "absent"

#guard optional.run (live []) == some "absent"
#guard optional.run (live complete) == some "csi"

/-- error: `access` comes from an earlier `←` in this ado block, so it can't decide what is read -/
#guard_msgs in
example : Read String := ado
  let access ← mgmt.read tenantAccess
  let node ← mgmt.read (.input access.value.reveal : Value CsiKeys "rook-ceph")
  return node.userID

def tenantNote (name : String) (ns : Namespace) : Object (ConfigMap StringMap) ns :=
  { metadata.name := name, body.data := { "note" := name } }

def capiConfig (keys : CsiKeys) (ns : Namespace) : Object (ConfigMap StringMap) ns :=
  { metadata.name := "capi-config", body.data := { "user" := keys.userID } }

#guard_msgs in
def bothBranches : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  let node ← mgmt.read? rookNode
  cluster mgmt ado
    namespaced "storage" ado
      match node with
      | some keys => capiConfig keys
      | none => tenantNote "absent"

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle once its reads resolve:
duplicate object ConfigMap tenants/capi-config in mgmt
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  let node ← mgmt.read rookNode
  cluster mgmt (capiConfig node "tenants")

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
namespace csi is not declared in tenant-a: use namespaced "csi" ado …
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  cluster tenantA (tenantNote "storage" "csi")

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: an object's id, namespace or cluster depends on what is read from Secret tenants/tenant-a-kubeconfig in mgmt
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  let access ← mgmt.read tenantAccess
  cluster access.value.reveal (namespaced "csi" (tenantNote "first"))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: an object's id, namespace or cluster depends on what is read from Secret rook-ceph/rook-csi-rbd-node in mgmt
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  let node ← mgmt.read rookNode
  cluster mgmt (namespaced "tenants" (tenantNote node.userID))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle once its reads resolve:
namespace tenants is declared more than once in mgmt
duplicate object ConfigMap tenants/capi-config in mgmt
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  let node ← mgmt.read? rookNode
  cluster mgmt ado
    match node with
    | some _ => namespaced "tenants" (config "capi")
    | none => pure ()

def tenantSettings : Value Access "kube-system" := .output ([] : List ObjectId) "tenant-settings"

def settingsNote (settings : Access) (ns : Namespace) : Object (ConfigMap StringMap) ns :=
  { metadata.name := "settings", body.data := { "value" := settings.value.reveal } }

def firstAgain (settings : Access) (ns : Namespace) : Object (ConfigMap StringMap) ns :=
  { metadata.name := "first", body.data := { "value" := settings.value.reveal } }

def nested : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  cluster tenantA ado
    namespaced "csi" (tenantNote "first")
    let settings ← tenantA.read tenantSettings
    namespaced "settings" (settingsNote settings)

def nestedLive (object : LiveObject) : Option Json :=
  if object.id == tenantSettings.id && object.cluster == tenantA then some (secretJson [("value", "on")]) else none

#guard (nested.deferred.flatMap (·.read.reads)).map toString == ["Secret kube-system/tenant-settings in tenant-a"]
#guard (nested.deferred.head?.bind (·.resolve nestedLive)).map (fun (objects, _) =>
    objects.map fun o => (toString o.id, o.cluster.map toString)) ==
  some [("Namespace settings", some "tenant-a"), ("ConfigMap settings/settings", some "tenant-a")]

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle once its reads resolve:
duplicate object ConfigMap csi/first in tenant-a
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  cluster tenantA ado
    namespaced "csi" (tenantNote "first")
    let settings ← tenantA.read tenantSettings
    namespaced "settings" (settingsNote settings)
    firstAgain settings "csi"

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: an object's id, namespace or cluster depends on what is read from Secret kube-system/tenant-settings in tenant-a
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  cluster tenantA ado
    let settings ← tenantA.read tenantSettings
    namespaced "csi" (tenantNote settings.value.reveal)

def otherAccess : Value Access "tenants" := .output ([] : List ObjectId) "tenant-b-kubeconfig"

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
cluster tenant-a is declared in more than one place or with different connections
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt ado
    namespaced "tenants" (config "capi")
    cluster tenantA (via := tenantConnection) (namespaced "csi" (tenantNote "first"))
    cluster tenantA (via := .secret (otherAccess.key .value)) (namespaced "settings" (tenantNote "second"))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
cluster mgmt is declared in more than one place or with different connections
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt ado
    namespaced "tenants" (config "capi")
    cluster tenantA (via := tenantConnection) ado
      cluster mgmt (namespaced "settings" (tenantNote "second"))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
cluster tenant-a reads its kubeconfig from a Secret, so it has to be nested in the cluster holding that Secret
-/
#guard_msgs in
example : Manifest := .of ado
  cluster tenantA (via := tenantConnection) (namespaced "csi" (tenantNote "first"))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle once its reads resolve:
cluster tenant-a is only declared after a read: move the read inside its cluster block
-/
#guard_msgs in
example : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  let node ← mgmt.read rookNode
  cluster tenantA (mirrored node)

def sameCluster : Manifest := .of ado
  cluster mgmt (namespaced "tenants" (config "capi"))
  cluster tenantA (namespaced "csi" (tenantNote "first"))
  cluster tenantA (namespaced "settings" (tenantNote "second"))

end Tests.Read
