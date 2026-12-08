import Togepi.Cluster
open Lean Togepi

namespace Tests.Cluster

def live (apiVersion kind name : String) (ns : Option String) (owner : String) (manager : String := "togepi") : Json :=
  Json.mkObj
    [ ("apiVersion", toJson apiVersion), ("kind", toJson kind)
    , ("metadata", compactObject
        [ ("name", toJson name), ("namespace", toJson ns)
        , ("labels", Json.mkObj [(ownerLabel, toJson owner)])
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
