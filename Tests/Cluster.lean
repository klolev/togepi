import Togepi.Cluster
open Lean Togepi

namespace Tests.Cluster

instance : Coe ObjectId AnyObject := ⟨fun id => { id, json := id.stub }⟩

def live (apiVersion kind name : String) (ns : Option String) (owner : String) (manager : String := "togepi")
    (hash : Option String := none) : Json :=
  Json.mkObj
    [ ("apiVersion", toJson apiVersion), ("kind", toJson kind)
    , ("metadata", compactObject
        [ ("name", toJson name), ("namespace", toJson ns)
        , ("labels", Json.mkObj [(ownerLabel, toJson owner)])
        , ("annotations", (hash.map fun h => Json.mkObj [(hashAnnotation, toJson h)]).getD .null)
        , ("managedFields", Json.arr #[Json.mkObj [("manager", toJson manager), ("operation", "Apply")]]) ]) ]

def web : ObjectId := ⟨⟨"apps", "v1", "Deployment"⟩, "web", some "prod"⟩
def config : ObjectId := ⟨⟨"", "v1", "ConfigMap"⟩, "web-config", some "prod"⟩

#guard (stamp "Infra.prod" (Json.mkObj [("metadata", Json.mkObj [("name", "web")])])).compress ==
  "{\"metadata\":{\"labels\":{\"app.kubernetes.io/managed-by\":\"togepi\",\"togepi.dev/manifest\":\"Infra.prod\"},\"name\":\"web\"}}"

#guard (stamp "Infra.prod" (Json.mkObj [("metadata", Json.mkObj [("labels", Json.mkObj [("app", "web")])])])).compress ==
  "{\"metadata\":{\"labels\":{\"app\":\"web\",\"app.kubernetes.io/managed-by\":\"togepi\",\"togepi.dev/manifest\":\"Infra.prod\"}}}"

#guard validLabelValue "Infra.prod" && !validLabelValue "Infra.«prod env»" && !validLabelValue "Infra."

#guard ObjectId.ofJson? (live "apps/v1" "Deployment" "web" (some "prod") "Infra.prod") == some web
#guard ObjectId.ofJson? (config.stub) == some config

#guard (plan "Infra.prod" [web] [live "apps/v1" "Deployment" "web" (some "prod") "Infra.prod"]).prune == []

#guard (plan "Infra.prod" [web]
  [ live "apps/v2" "Deployment" "web" (some "prod") "Infra.prod"
  , live "v1" "ConfigMap" "web-config" (some "prod") "Infra.prod"
  , live "v1" "ConfigMap" "web-config" (some "prod") "Infra.prod" (manager := "endpointslice-controller")
  , live "v1" "ConfigMap" "web-config" (some "staging") "Infra.staging" ]).prune == [config]

#guard (plan "Infra.prod" [web] [live "apps/v1" "Deployment" "web" (some "prod") "Infra.staging"]).conflicts ==
  [(web, "Infra.staging")]

end Tests.Cluster

namespace Tests.Cluster

#guard (plan "Infra.prod" []
  [ live "v1" "Namespace" "prod" none "Infra.prod"
  , live "v1" "ConfigMap" "web-config" (some "prod") "Infra.prod" ]).prune.map (·.gvk.kind) == ["ConfigMap", "Namespace"]

end Tests.Cluster

namespace Tests.Cluster

def fast : ObjectId := ⟨⟨"storage.k8s.io", "v1", "StorageClass"⟩, "fast", none⟩
def recreated : AnyObject :=
  { id := fast, json := Json.mkObj [("metadata", Json.mkObj [("name", "fast")]), ("provisioner", "a")], recreateOnChange := true }

#guard ((recreated.stamped "Infra.prod").getObjValD "metadata").getObjValD "annotations" ==
  Json.mkObj [(hashAnnotation, toJson recreated.hash)]
#guard ((AnyObject.stamped "Infra.prod" (config : AnyObject)).getObjValD "metadata").getObjValD "annotations" == .null

#guard (plan "Infra.prod" [recreated] [live "storage.k8s.io/v1" "StorageClass" "fast" none "Infra.prod" (hash := "old")]).recreate == [fast]
#guard (plan "Infra.prod" [recreated] [live "storage.k8s.io/v1" "StorageClass" "fast" none "Infra.prod" (hash := recreated.hash)]).recreate == []
#guard (plan "Infra.prod" [recreated] [live "storage.k8s.io/v1" "StorageClass" "fast" none "Infra.prod"]).recreate == []
#guard (plan "Infra.prod" [recreated] [live "storage.k8s.io/v1" "StorageClass" "fast" none "Infra.prod"]).unhashed.map (·.id) == [fast]
#guard (plan "Infra.prod" [recreated] []).unhashed.isEmpty
#guard (plan "Infra.prod" [{ recreated with recreateOnChange := false }]
  [live "storage.k8s.io/v1" "StorageClass" "fast" none "Infra.prod" (hash := "old")]).recreate == []

def buildJob : ObjectId := ⟨⟨"batch", "v1", "Job"⟩, "build", some "builds"⟩
def job : AnyObject := { id := buildJob, json := Json.mkObj [("metadata", Json.mkObj [("name", "build")])] }
def failed (object : Json) : Json :=
  object.setObjVal! "status" (Json.mkObj [("conditions", Json.arr #[Json.mkObj [("type", "Failed"), ("status", "True")]])])

#guard job.recreates
#guard (plan "Infra.prod" [job] [live "batch/v1" "Job" "build" (some "builds") "Infra.prod" (hash := "old")]).recreate == [buildJob]
#guard (plan "Infra.prod" [job] [live "batch/v1" "Job" "build" (some "builds") "Infra.prod" (hash := job.hash)]).recreate == []
#guard (plan "Infra.prod" [job] [failed (live "batch/v1" "Job" "build" (some "builds") "Infra.prod" (hash := job.hash))]).recreate == [buildJob]

end Tests.Cluster

namespace Tests.Cluster

def widgets : AnyObject :=
  { id := ⟨⟨"apiextensions.k8s.io", "v1", "CustomResourceDefinition"⟩, "widgets.example.com", none⟩
    json := Json.mkObj [("spec", Json.mkObj [("group", "example.com"), ("names", Json.mkObj [("kind", "Widget")])])] }

#guard widgets.readyCheck? == some (.condition "Established")

end Tests.Cluster
