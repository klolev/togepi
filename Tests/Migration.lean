import Togepi.Deployed
import Tests.Codegen
import Tests.Read
open Lean Togepi Togepi.Migration

namespace Tests.Migration

def parse (text : String) : Json := (Json.parse text).toOption.getD .null

def statefulSet (storage : String) (retention : String := "Retain") : Json := parse s!"\{
  \"apiVersion\": \"apps/v1\", \"kind\": \"StatefulSet\", \"metadata\": \{\"name\": \"postgres\", \"namespace\": \"db\"},
  \"spec\": \{\"replicas\": 1, \"persistentVolumeClaimRetentionPolicy\": \{\"whenDeleted\": \"{retention}\"},
    \"volumeClaimTemplates\": [\{\"metadata\": \{\"name\": \"data\"}, \"spec\": \{\"resources\": \{\"requests\": \{\"storage\": \"{storage}\"}}}}]}}"

def statefulSetId : ObjectId := ⟨⟨"apps", "v1", "StatefulSet"⟩, "postgres", some "db"⟩

#guard Immutable.changes statefulSetId (statefulSet "10Gi") (statefulSet "20Gi")
  == ["spec (only replicas, ordinals, template, updateStrategy, revisionHistoryLimit, persistentVolumeClaimRetentionPolicy, minReadySeconds can change)"]
#guard Immutable.changes statefulSetId (statefulSet "10Gi") ((statefulSet "10Gi").setObjVal! "spec"
  (((statefulSet "10Gi").getObjValD "spec").setObjVal! "replicas" 3)) == []

def claim (storage : String) : Json := parse s!"\{\"spec\": \{\"accessModes\": [\"ReadWriteOnce\"], \"resources\": \{\"requests\": \{\"storage\": \"{storage}\"}}}}"
def claimId : ObjectId := ⟨⟨"", "v1", "PersistentVolumeClaim"⟩, "data", some "db"⟩

#guard Immutable.changes claimId (claim "10Gi") (claim "1.5Ti") == []
#guard Immutable.changes claimId (claim "10Gi") (claim "5000Mi") == ["spec.resources.requests.storage (it can only grow)"]

def database : Json := parse r#"{"apiVersion": "v1", "kind": "Namespace", "metadata": {"name": "db"}}"#
def web (image : String) : Json := parse s!"\{\"apiVersion\": \"apps/v1\", \"kind\": \"Deployment\", \"metadata\": \{\"name\": \"web\", \"namespace\": \"db\"}, \"spec\": \{\"image\": \"{image}\"}}"

def exported (objects : List Json) : Json :=
  .arr (objects.toArray.map fun object => Json.mkObj [("cluster", .null), ("object", object), ("persistent", false)])

def state (objects : List Json) : State := (stateOf (exported objects)).toOption.getD []

def plan (deployed desired : List Json) (acknowledged : List ObjectId := []) : List String :=
  let desired := state desired
  match Migration.generate { acknowledged } (state deployed) desired with
  | .ok plan => plan.describe
  | .error problems => problems.map ("refused: " ++ ·)

#guard plan [database, web "a", statefulSet "10Gi"] [database, web "b", statefulSet "10Gi"]
  == ["update Deployment db/web"]
#guard plan [database, statefulSet "10Gi"] [database, statefulSet "20Gi"]
  == ["replace StatefulSet db/postgres: spec (only replicas, ordinals, template, updateStrategy, revisionHistoryLimit, persistentVolumeClaimRetentionPolicy, minReadySeconds can change) can't change"]
#guard plan [database, statefulSet "10Gi" "Delete"] [database, statefulSet "20Gi" "Delete"]
  == ["refused: StatefulSet db/postgres has to be replaced (spec (only replicas, ordinals, template, updateStrategy, revisionHistoryLimit, persistentVolumeClaimRetentionPolicy, minReadySeconds can change) can't change), which deletes PersistentVolumeClaim db/data-postgres-*"]
#guard plan [database, web "a", statefulSet "10Gi"] []
  == ["refused: removing Namespace db deletes PersistentVolumeClaim db/data-postgres-*"]
#guard plan [database, web "a", statefulSet "10Gi"] [] [⟨⟨"", "v1", "PersistentVolumeClaim"⟩, "data-postgres-*", some "db"⟩]
  == ["delete Namespace db"]
#guard plan [database, web "a"] [database]
  == ["delete Deployment db/web"]

def typedPlan (deployed desired : List AnyObject) : List String :=
  match Migration.generate {} (stateOfObjects deployed) (stateOfObjects desired) with
  | .ok plan => plan.describe
  | .error problems => problems.map ("refused: " ++ ·)

#guard typedPlan [Codegen.deployed "prod"] [Codegen.changed "prod"] ==
  ["replace Widget prod/gear: spec: type is immutable; spec.labels: fixed label values can't change; \
    spec.parts: parts can't shrink; spec.replicas: replicas can only grow"]

def deployedWidget (apiVersion version : String) (spec : String) : State :=
  (stateOf (parse s!"[\{\"cluster\": null, \"version\": \"{version}\", \"object\": \{\"apiVersion\": \"{apiVersion}\", \"kind\": \"Widget\", \"metadata\": \{\"name\": \"gear\", \"namespace\": \"prod\"}, \"spec\": {spec}}}]")).toOption.getD []

def compared (deployed : State) (acknowledged : List ObjectId := []) : List String × Bool :=
  let comparison := compare acknowledged deployed (stateOfObjects [Codegen.deployed "prod"])
  (comparison.problems ++ comparison.notes, comparison.used.contains (Codegen.deployed "prod" : AnyObject).id)

#guard compared (deployedWidget "example.com/v1" "1.0.0" r#"{"size": "Small", "legacy": "30s", "type": "spur"}"#) ==
  (["Widget prod/gear: spec.legacy is set as deployed but the current types have no place for it, so applying drops it"], false)
#guard compared (deployedWidget "example.com/v1" "1.0.0" r#"{"size": "Small", "legacy": "30s"}"#)
    [(Codegen.deployed "prod" : AnyObject).id] == ([], true)
#guard (compared (deployedWidget "example.com/v1" "1.0.0" r#"{"size": "Huge", "type": "spur"}"#)).1 ==
  ["Widget prod/gear as deployed doesn't fit the current types: spec: size: expected one of Small, Large"]

#guard ({ compared := [("prod", "at 93396aab65bd"), ("staging", "from its live objects")], steps := ["update Widget prod/gear"]
          notes := ["a note"] } : Planned).report ==
  "compared with what's deployed: prod at 93396aab65bd, staging from its live objects\nupdate Widget prod/gear\nnote: a note\n"

def stamped (json : Json) (owner : String := "Tests.lab") : Json :=
  let metadata := (json.getObjValD "metadata").setObjVal! "labels" (Json.mkObj [("togepi.dev/manifest", Json.str owner)])
  (json.setObjVal! "metadata" metadata).setObjVal! "metadata"
    (metadata.setObjVal! "managedFields" (Json.arr #[Json.mkObj [("manager", "togepi"), ("operation", "Apply")]]))

def live : List Json :=
  [ stamped (parse r#"{"apiVersion": "v1", "kind": "Namespace", "metadata": {"name": "database"}}"#)
  , stamped (parse r#"{"apiVersion": "v1", "kind": "PersistentVolumeClaim", "metadata": {"name": "data", "namespace": "database"}, "spec": {"storageClassName": "fast"}}"#)
  , stamped (parse r#"{"apiVersion": "v1", "kind": "ConfigMap", "metadata": {"name": "other", "namespace": "database"}}"#) "Tests.other"
  , parse r#"{"apiVersion": "v1", "kind": "ConfigMap", "metadata": {"name": "manual", "namespace": "database"}}"# ]

def liveCompared (desired : List Json) (acknowledged : List ObjectId := []) : List String :=
  let desired := (stateOf (exported desired)).toOption.getD []
  let comparison := compare acknowledged (stateOfLive none "Tests.lab" live desired) desired
  comparison.steps ++ comparison.problems

#guard (stateOfLive none "Tests.lab" live []).map (·.id.name) == ["database", "data"]
#guard liveCompared [live[0]!, live[1]!] == []
#guard liveCompared [live[0]!] == ["removing PersistentVolumeClaim database/data deletes PersistentVolumeClaim database/data"]
#guard liveCompared [] == ["removing Namespace database deletes PersistentVolumeClaim database/data"]
#guard liveCompared [] ((ObjectId.ofJson? live[1]!).toList) == ["delete Namespace database"]

#guard typedPlan [] [] == []
#guard (Migration.generate {} (deployedWidget "example.com/v2beta1" "2.0.0" r#"{"size": "Small", "type": "spur"}"#)
    (stateOfObjects [Codegen.deployed "prod"])).toOption.map (·.describe) == some ["update Widget prod/gear"]

def access : Reference (Secret Tests.Read.Access) "tenants" := .existing "tenant-a-kubeconfig"
def capiCluster : Json := parse r#"{"apiVersion": "cluster.x-k8s.io/v1beta1", "kind": "Cluster", "metadata": {"name": "tenant-a", "namespace": "tenants"}}"#
def tenantA : Cluster := .fromSecret "tenant-a" "mgmt" (access.key .value) (createdBy := ObjectId.ofJson? capiCluster)
def tenants : Json := parse r#"{"apiVersion": "v1", "kind": "Namespace", "metadata": {"name": "tenants"}}"#
def tenantData : Json := parse r#"{"apiVersion": "v1", "kind": "PersistentVolumeClaim", "metadata": {"name": "data", "namespace": "db"}}"#

def onCluster (cluster : Cluster) (object : Json) (persistent : Bool := false) : Json :=
  Json.mkObj [("cluster", toJson cluster.name), ("createdBy", creatorJson cluster), ("object", object), ("persistent", persistent)]

def fleet (withCapi withTenant : Bool := true) : Json :=
  .arr <| ((if withCapi then [onCluster "mgmt" tenants, onCluster "mgmt" capiCluster] else [onCluster "mgmt" tenants])
    ++ if withTenant then [onCluster tenantA database, onCluster tenantA tenantData true] else []).toArray

def fleetPlan (desired : Json) (acknowledged : List ObjectId := []) : List String :=
  match Migration.generate { acknowledged } ((stateOf (fleet)).toOption.getD []) ((stateOf desired).toOption.getD []) with
  | .ok plan => plan.describe
  | .error problems => problems.map ("refused: " ++ ·)

#guard fleetPlan (fleet) == []
#guard fleetPlan (fleet (withCapi := false) (withTenant := false)) ==
  ["refused: removing Cluster tenants/tenant-a on mgmt deletes PersistentVolumeClaim db/data on tenant-a"]
#guard fleetPlan (.arr #[]) ==
  ["refused: removing Namespace tenants on mgmt deletes PersistentVolumeClaim db/data on tenant-a"]
#guard fleetPlan (fleet (withCapi := false) (withTenant := false)) ((ObjectId.ofJson? tenantData).toList) ==
  ["delete Cluster tenants/tenant-a on mgmt"]

#guard fleetPlan (fleet (withCapi := false)) ((ObjectId.ofJson? tenantData).toList) ==
  ["refused: Namespace db on tenant-a is still declared, but another removal deletes it",
   "refused: PersistentVolumeClaim db/data on tenant-a is still declared, but another removal deletes it"]

end Tests.Migration
