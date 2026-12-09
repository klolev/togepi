import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Bundle

def prod : Manifest := { bundle := namespaces ++ app "web" "prod" ++ app "api" "prod" ++ ⟨[role]⟩ }

#guard (toJson prod).getArr?.toOption.map (·.size) == some 6

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
duplicate object ConfigMap prod/web-config
duplicate object Pod prod/web
-/
#guard_msgs in
example : Manifest := { bundle := namespaces ++ app "web" "prod" ++ app "web" "prod" }

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
namespace prod is not declared: use namespaced "prod" ado …
namespace staging is not declared: use namespaced "staging" ado …
-/
#guard_msgs in
example : Manifest := { bundle := app "web" "prod" ++ app "api" "prod" ++ app "web" "staging" }

example : Manifest := { bundle := app "web" .default ++ app "dns" .kubeSystem }

def team := Namespace.object "prod" { "team" := "web" }

def withNamespace : Manifest := { bundle := app "web" "prod" ++ ⟨[team]⟩ }

#guard (toJson (Namespace.object "prod")).compress == "{\"apiVersion\":\"v1\",\"kind\":\"Namespace\",\"metadata\":{\"name\":\"prod\"}}"
#guard (withNamespace.ordered.map (·.id.gvk.kind)).take 2 == ["Namespace", "ConfigMap"]
#guard withNamespace.toYaml.startsWith "apiVersion: v1\nkind: Namespace\nmetadata:\n  labels:\n    team: web\n  name: prod\n"

def webConfig (ns : Namespace) := config "web" ns

def built : Manifest := .of ado
  namespaced "heck" ado
    webConfig
    app "api"
  for env in ["a", "b"] do
    namespaced env (app "web")
  namespaced .kubeSystem webConfig
  role

#guard built.bundle.objects.map (toString ·.id) ==
  [ "Namespace heck", "ConfigMap heck/web-config", "ConfigMap heck/api-config", "Pod heck/api"
  , "Namespace a", "ConfigMap a/web-config", "Pod a/web", "Namespace b", "ConfigMap b/web-config", "Pod b/web"
  , "ConfigMap kube-system/web-config", "ClusterRole reader" ]

/-- error: Application type mismatch: The argument
  role
has type
  Object ClusterRole ()
but is expected to have type
  Namespaced Unit
in the application
  @namespaced "heck" role -/
#guard_msgs in
example : Manifest := .of ado
  namespaced "heck" ado
    role

/-- error: Application type mismatch: The argument
  webConfig "other"
has type
  Object (ConfigMap AppConfig) "other"
but is expected to have type
  Namespaced Unit
in the application
  @namespaced "heck" (webConfig "other") -/
#guard_msgs in
example : Manifest := .of ado
  namespaced "heck" ado
    webConfig "other"

/-- error: Application type mismatch: The argument
  webConfig
has type
  (ns : Namespace) → Object (ConfigMap AppConfig) ns
but is expected to have type
  Fleet Unit
in the application
  @Manifest.of webConfig -/
#guard_msgs in
example : Manifest := .of ado
  webConfig

def withRole (ns : Namespace) : Bundle := app "web" ns ++ ⟨[role]⟩

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
ClusterRole reader is cluster-scoped but declared in namespace heck
-/
#guard_msgs in
example : Manifest := .of ado
  namespaced "heck" withRole

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
namespace heck is declared more than once
duplicate object ConfigMap heck/web-config
-/
#guard_msgs in
example : Manifest := .of ado
  namespaced "heck" webConfig
  namespaced "heck" webConfig

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
namespace default is built in and can't be declared
-/
#guard_msgs in
example : Manifest := { bundle := ⟨[Namespace.object .default]⟩ }

def fleet : Manifest := .of ado
  kubeconfig "eu" ado
    role
    namespaced "web" (app "web")
  kubeconfig { context := "us", path := "/etc/us.yaml" } ado
    namespaced "web" (app "web")

#guard fleet.bundle.objects.map (fun o => (toString ·) <$> o.cluster) ==
  [some "eu", some "eu", some "eu", some "eu", some "us of /etc/us.yaml", some "us of /etc/us.yaml", some "us of /etc/us.yaml"]
#guard fleet.toYaml.startsWith "# eu\napiVersion: v1\nkind: Namespace\n"
#guard (fleet.toYaml.splitOn "# us of /etc/us.yaml\napiVersion: v1\nkind: Namespace\n").length == 2

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
namespace web is declared more than once in eu
duplicate object ConfigMap web/web-config in eu
duplicate object Pod web/web in eu
namespace api is not declared in us: use namespaced "api" ado …
-/
#guard_msgs in
example : Manifest := .of ado
  kubeconfig "eu" ado
    namespaced "web" (app "web")
    namespaced "api" (app "api")
  kubeconfig "eu" (namespaced "web" (app "web"))
  kubeconfig "us" (app "api" "api")

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
ClusterRole reader is outside every kubeconfig block, but other objects are in one
-/
#guard_msgs in
example : Manifest := .of ado
  role
  kubeconfig "eu" (namespaced "web" (app "web"))

/-- error: Application type mismatch: The argument
  kubeconfig { context := some "us" } (namespaced "web" fun ns => Builder.emitIn ns (app "web" ns).objects)
has type
  Fleet Unit
but is expected to have type
  Builder Unit
in the application
  kubeconfig { context := some "eu" }
    (kubeconfig { context := some "us" } (namespaced "web" fun ns => Builder.emitIn ns (app "web" ns).objects)) -/
#guard_msgs in
example : Manifest := .of ado
  kubeconfig "eu" ado
    kubeconfig "us" (namespaced "web" (app "web"))

end Tests.Bundle

namespace Tests.Bundle

def labelled : Manifest := .of (namespaced "storage" (labels := { "pod-security.kubernetes.io/enforce" := "privileged" }) (app "web"))

#guard (labelled.bundle.objects.head?.map (·.json.getObjValD "metadata" |>.getObjValD "labels" |>.compress)) ==
  some "{\"pod-security.kubernetes.io/enforce\":\"privileged\"}"

end Tests.Bundle
