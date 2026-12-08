import Tests.Fixtures
open Lean Togepi

namespace Tests.Read

structure CsiKeys where
  userID : String
  userKey : String
  deriving Keys

structure Access where
  value : String
  deriving Keys

def mgmt : Kubeconfig := "mgmt"

def rookNode : Reference (Secret CsiKeys) "rook-ceph" := .existing "rook-csi-rbd-node"
def tenantAccess : Reference (Secret Access) "tenants" := .existing "tenant-a-kubeconfig"

def secretJson (pairs : List (String × String)) : Json :=
  Json.mkObj [("data", Json.mkObj (pairs.map fun (key, value) => (key, toJson (base64 value.toUTF8))))]

def live (present : List (ObjectId × Json)) (object : LiveObject) : Option Json :=
  (present.find? (·.1 == object.id)).map (·.2)

def mirrored (keys : CsiKeys) : Object (Secret CsiKeys) "kube-system" :=
  { metadata.name := "rook-csi-rbd-node", body.data := keys }

def tenant : Fleet Unit := do
  kubeconfig mgmt (namespaced "tenants" (config "capi"))
  ado
    let access ← mgmt.read tenantAccess
    let node ← mgmt.read rookNode
    return kubeconfig (.ofContents "tenant-a" access.value) (mirrored node)

def manifest : Manifest := .of tenant

#guard manifest.bundle.objects.length == 2
#guard (manifest.deferred.flatMap (·.read.reads)).map toString ==
  ["Secret tenants/tenant-a-kubeconfig in mgmt", "Secret rook-ceph/rook-csi-rbd-node in mgmt"]

def resolved (present : List (ObjectId × Json)) : Option (List AnyObject) :=
  manifest.deferred.head?.bind (·.resolve (live present))

#guard (resolved []).isNone
#guard (resolved [(tenantAccess.id, secretJson [("value", "apiVersion: v1")])]).isNone
#guard (resolved [(tenantAccess.id, secretJson [("value", "apiVersion: v1")]),
  (rookNode.id, secretJson [("userID", "csi")])]).isNone

def complete : List (ObjectId × Json) :=
  [(tenantAccess.id, secretJson [("value", "apiVersion: v1")]), (rookNode.id, secretJson [("userID", "csi"), ("userKey", "k3y")])]

#guard (resolved complete).any fun objects => objects.map (·.cluster) == [some (.ofContents "tenant-a" "apiVersion: v1")]
#guard (resolved complete).any fun objects => objects.map (·.json.getObjValD "stringData" |>.compress) ==
  ["{\"userID\":\"csi\",\"userKey\":\"k3y\"}"]

def optional : Read String := ado
  let node ← mgmt.read? rookNode
  return match node with
    | some keys => keys.userID
    | none => "absent"

#guard optional.run (live []) == some "absent"
#guard optional.run (live complete) == some "csi"

/-- error: `access` comes from an earlier `←` in this ado block, so it can only be used in the final `pure` -/
#guard_msgs in
example : Read String := ado
  let access ← mgmt.read tenantAccess
  let node ← mgmt.read (.existing access.value : Reference (Secret CsiKeys) "rook-ceph")
  return node.userID

def tenantNote (name : String) (ns : Namespace) : Object (ConfigMap StringMap) ns :=
  { metadata.name := name, body.data := { "note" := name } }

def capiConfig (keys : CsiKeys) (ns : Namespace) : Object (ConfigMap StringMap) ns :=
  { metadata.name := "capi-config", body.data := { "user" := keys.userID } }

#guard_msgs in
def bothBranches : Manifest := .of do
  kubeconfig mgmt (namespaced "tenants" (config "capi"))
  ado
    let node ← mgmt.read? rookNode
    return kubeconfig mgmt do
      namespaced "storage" do
        match node with
        | some keys => capiConfig keys
        | none => tenantNote "absent"

/--
error: could not synthesize default value for parameter 'checked' using tactics
---
error: invalid bundle once its reads resolve:
duplicate object ConfigMap tenants/capi-config in mgmt
-/
#guard_msgs in
example : Manifest := .of do
  kubeconfig mgmt (namespaced "tenants" (config "capi"))
  ado
    let node ← mgmt.read rookNode
    return kubeconfig mgmt (capiConfig node "tenants")

/--
error: could not synthesize default value for parameter 'checked' using tactics
---
error: invalid bundle once its reads resolve:
namespace csi is not declared in tenant-a: use namespaced "csi" do …
-/
#guard_msgs in
example : Manifest := .of do
  kubeconfig mgmt (namespaced "tenants" (config "capi"))
  ado
    let access ← mgmt.read tenantAccess
    return kubeconfig (.ofContents "tenant-a" access.value) (tenantNote "storage" "csi")

/--
error: could not synthesize default value for parameter 'checked' using tactics
---
error: an object's id, namespace or cluster depends on what is read from Secret rook-ceph/rook-csi-rbd-node in mgmt
-/
#guard_msgs in
example : Manifest := .of do
  kubeconfig mgmt (namespaced "tenants" (config "capi"))
  ado
    let node ← mgmt.read rookNode
    return kubeconfig mgmt (namespaced "tenants" (tenantNote node.userID))

/--
error: could not synthesize default value for parameter 'checked' using tactics
---
error: invalid bundle once its reads resolve:
namespace tenants is declared more than once in mgmt
duplicate object ConfigMap tenants/capi-config in mgmt
-/
#guard_msgs in
example : Manifest := .of do
  kubeconfig mgmt (namespaced "tenants" (config "capi"))
  ado
    let node ← mgmt.read? rookNode
    return kubeconfig mgmt do
      match node with
      | some _ => namespaced "tenants" (config "capi")
      | none => pure ()

end Tests.Read
