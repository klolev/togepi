import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Volumes

def fast : Object StorageClass () :=
  { metadata.name := "fast"
    body := { provisioner := "ebs.csi.aws.com", parameters := { "type" := "gp3" }, reclaimPolicy := some .retain,
              volumeBindingMode := some .waitForFirstConsumer, allowVolumeExpansion := some true } }

#guard (toJson fast).compress ==
  "{\"allowVolumeExpansion\":true,\"apiVersion\":\"storage.k8s.io/v1\",\"kind\":\"StorageClass\",\"metadata\":{\"name\":\"fast\"},\"parameters\":{\"type\":\"gp3\"},\"provisioner\":\"ebs.csi.aws.com\",\"reclaimPolicy\":\"Retain\",\"volumeBindingMode\":\"WaitForFirstConsumer\"}"

#guard (toJson ({ metadata.name := "local", body.provisioner := "rancher.io/local-path" } : Object StorageClass ())).compress ==
  "{\"apiVersion\":\"storage.k8s.io/v1\",\"kind\":\"StorageClass\",\"metadata\":{\"name\":\"local\"},\"provisioner\":\"rancher.io/local-path\"}"

def data (ns : Namespace) : Object PersistentVolumeClaim ns :=
  { metadata := { name := "data" }, body := { storage := "10Gi", storageClass := fast.ref } }

def cache (ns : Namespace) : Object PersistentVolumeClaim ns :=
  { metadata := { name := "cache" }, body := { storage := "1Gi", storageClass := some (.existing "standard") } }

#guard ((toJson (cache "prod")).getObjValD "spec").getObjValD "storageClassName" == "standard"

def storage : Manifest := .of ado
  fast
  namespaced "prod" ado
    data
    cache

def shared (ns : Namespace) : Object PersistentVolumeClaim ns :=
  { metadata := { name := "shared" }, body := { storage := "1Gi", accessModes := [.readWriteMany] } }

def single (ns : Namespace) (name := "single") :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := name }
    body :=
      { labels := { "app" := "single" }
        strategy := .recreate
        spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (data ns) } } } } } }

def many (ns : Namespace) (replicas : Nat) (name := "many") :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := name }
    body :=
      { replicas := replicas
        labels := { "app" := "many" }
        spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (shared ns) } } } } } }

#guard (toJson (data "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"PersistentVolumeClaim\",\"metadata\":{\"name\":\"data\",\"namespace\":\"prod\"},\"spec\":{\"accessModes\":[\"ReadWriteOnce\"],\"resources\":{\"requests\":{\"storage\":\"10Gi\"}},\"storageClassName\":\"fast\"}}"
#guard (toJson (single "prod")).compress ==
  "{\"apiVersion\":\"apps/v1\",\"kind\":\"Deployment\",\"metadata\":{\"name\":\"single\",\"namespace\":\"prod\"},\"spec\":{\"replicas\":1,\"selector\":{\"matchLabels\":{\"app\":\"single\"}},\"strategy\":{\"type\":\"Recreate\"},\"template\":{\"metadata\":{\"labels\":{\"app\":\"single\"}},\"spec\":{\"containers\":[{\"image\":\"worker\",\"name\":\"worker\",\"volumeMounts\":[{\"mountPath\":\"/data\",\"name\":\"pvc-data\"}]}],\"volumes\":[{\"name\":\"pvc-data\",\"persistentVolumeClaim\":{\"claimName\":\"data\"}}]}}}}"

/--
error: could not synthesize default value for field 'exclusiveRollout' of 'Togepi.Deployment' using tactics
---
error: ReadWriteOnce claims can't be mounted by the old and new pods of a rolling update: use strategy := .recreate, or a maxSurge of 0: data
-/
#guard_msgs in
example (ns : Namespace) :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := "rolling" }
    body :=
      { labels := { "app" := "rolling" }
        spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (data ns) } } } } } }

def stopFirst (ns : Namespace) :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := "stop-first" }
    body :=
      { labels := { "app" := "stop-first" }
        strategy := .rollingUpdate { maxSurge := some 0, maxUnavailable := some "100%" }
        spec := {
          containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (data ns) } } }
          automountServiceAccountToken := some false } } }

#guard ((toJson (stopFirst "prod")).getObjValD "spec" |>.getObjValD "strategy").compress ==
  "{\"rollingUpdate\":{\"maxSurge\":0,\"maxUnavailable\":\"100%\"},\"type\":\"RollingUpdate\"}"
#guard ((toJson (stopFirst "prod")).getObjValD "spec" |>.getObjValD "template" |>.getObjValD "spec" |>.getObjValD "automountServiceAccountToken") == false

/--
error: could not synthesize default value for field 'singleReplicaClaims' of 'Togepi.Deployment' using tactics
---
error: ReadWriteOnce claims can't be mounted by more than one replica: data
-/
#guard_msgs in
example (ns : Namespace) :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := "many" }
    body :=
      { replicas := 3
        strategy := .recreate
        labels := { "app" := "many" }
        spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (data ns) } } } } } }

/--
error: could not synthesize default value for field 'singleReplicaClaims' of 'Togepi.Deployment' using tactics
---
error: ReadWriteOnce claims can't be mounted by more than one replica: can't be checked at compile time because some values aren't known
-/
#guard_msgs in
example (ns : Namespace) (replicas : Nat) :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := "many" }
    body :=
      { replicas := replicas
        strategy := .recreate
        labels := { "app" := "many" }
        spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (data ns) } } } } } }

/--
error: could not synthesize default value for field 'singleReplicaClaims' of 'Togepi.Deployment' using tactics
---
error: ReadWriteOnce claims can't be mounted by more than one replica: can't be checked at compile time because some values aren't known
-/
#guard_msgs in
example (ns : Namespace) (claim : Object PersistentVolumeClaim ns) :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := "generic" }
    body :=
      { replicas := 2
        strategy := .recreate
        labels := { "app" := "generic" }
        spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim claim } } } } } }

/--
error: could not synthesize default value for field 'noExclusiveClaims' of 'Togepi.DaemonSet' using tactics
---
error: a DaemonSet runs on every node, so it can't mount ReadWriteOnce claims: data
-/
#guard_msgs in
example (ns : Namespace) :=
  Object.of (DaemonSet StringMap []) ns
  { metadata := { name := "agent" }
    body :=
      { labels := { "app" := "agent" }
        spec := { containers := { "agent" := { image := "agent", volumeMounts := { "/data" := Volume.claim (data ns) } } } } } }

def db (ns : Namespace) :=
  Object.of (StatefulSet StringMap []) ns
  { metadata := { name := "db" }
    body :=
      { replicas := 3
        serviceName := "db"
        labels := { "app" := "db" }
        volumeClaimTemplates := { "pgdata" := { storage := "20Gi" } }
        spec := { containers := {
          "postgres" := {
            image := "postgres"
            volumeMounts := { "/var/lib/postgresql" := Volume.claimTemplate "pgdata", "/tmp" := Volume.emptyDir "scratch" } } } } } }

#guard (toJson (db "prod")).compress ==
  "{\"apiVersion\":\"apps/v1\",\"kind\":\"StatefulSet\",\"metadata\":{\"name\":\"db\",\"namespace\":\"prod\"},\"spec\":{\"replicas\":3,\"selector\":{\"matchLabels\":{\"app\":\"db\"}},\"serviceName\":\"db\",\"template\":{\"metadata\":{\"labels\":{\"app\":\"db\"}},\"spec\":{\"containers\":[{\"image\":\"postgres\",\"name\":\"postgres\",\"volumeMounts\":[{\"mountPath\":\"/var/lib/postgresql\",\"name\":\"pgdata\"},{\"mountPath\":\"/tmp\",\"name\":\"tmp-scratch\"}]}],\"volumes\":[{\"emptyDir\":{},\"name\":\"tmp-scratch\"}]}},\"volumeClaimTemplates\":[{\"metadata\":{\"name\":\"pgdata\"},\"spec\":{\"accessModes\":[\"ReadWriteOnce\"],\"resources\":{\"requests\":{\"storage\":\"20Gi\"}}}}]}}"

/--
error: could not synthesize default value for field 'declaredClaimTemplates' of 'Togepi.StatefulSet' using tactics
---
error: volume claim templates not declared on the StatefulSet: pgdata
-/
#guard_msgs in
example (ns : Namespace) :=
  Object.of (StatefulSet StringMap []) ns
  { metadata := { name := "db" }
    body :=
      { serviceName := "db"
        labels := { "app" := "db" }
        spec := { containers := { "postgres" := { image := "postgres", volumeMounts := { "/data" := Volume.claimTemplate "pgdata" } } } } } }

/--
error: could not synthesize default value for field 'noClaimTemplates' of 'Togepi.Deployment' using tactics
---
error: volume claim templates can only be used in a StatefulSet: pgdata
-/
#guard_msgs in
example (ns : Namespace) :=
  Object.of (Deployment StringMap []) ns
  { metadata := { name := "web" }
    body :=
      { labels := { "app" := "web" }
        spec := { containers := { "web" := { image := "nginx", volumeMounts := { "/data" := Volume.claimTemplate "pgdata" } } } } } }

def sharedFiles (ns : Namespace) : PodSpec [] ns :=
  let files := Volume.configMap (config "web" ns).ref
  { containers := {
      "web" := { image := "nginx", volumeMounts := { "/a" := files, "/b" := files.at "x" } },
      "sidecar" := { image := "busybox", volumeMounts := { "/c" := files.asReadOnly, "/d" := Volume.emptyDir "files" } } } }

#guard (toJson (sharedFiles "prod")).compress ==
  "{\"containers\":[{\"image\":\"nginx\",\"name\":\"web\",\"volumeMounts\":[{\"mountPath\":\"/a\",\"name\":\"cm-web-config\"},{\"mountPath\":\"/b\",\"name\":\"cm-web-config\",\"subPath\":\"x\"}]},{\"image\":\"busybox\",\"name\":\"sidecar\",\"volumeMounts\":[{\"mountPath\":\"/c\",\"name\":\"cm-web-config\",\"readOnly\":true},{\"mountPath\":\"/d\",\"name\":\"tmp-files\"}]}],\"volumes\":[{\"configMap\":{\"name\":\"web-config\"},\"name\":\"cm-web-config\"},{\"emptyDir\":{},\"name\":\"tmp-files\"}]}"

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: /a
-/
#guard_msgs in
example (ns : Namespace) : Container ns :=
  { image := "nginx", volumeMounts := { "/a" := Volume.emptyDir "x", "/a" := Volume.emptyDir "y" } }

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
ReadWriteOnce claim PersistentVolumeClaim prod/data is mounted by more than one workload: Deployment prod/single, Deployment prod/other
-/
#guard_msgs in
example : Manifest := { bundle := namespaces ++ ⟨[data "prod", single "prod", single "prod" "other"]⟩ }

example : Manifest := { bundle := namespaces ++ ⟨[shared "prod", many "prod" 2, many "prod" 2 "more"]⟩ }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
PersistentVolumeClaim prod/data: spec.resources.requests.storage should be a quantity like 100m or 1Gi, not "10GB"
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" fun ns => ado
  ({ metadata.name := "data", body.storage := "10GB" } : Object PersistentVolumeClaim ns))

end Tests.Volumes
