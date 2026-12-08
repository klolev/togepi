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
namespace prod is not in the manifest: add Namespace.object "prod"
namespace staging is not in the manifest: add Namespace.object "staging"
-/
#guard_msgs in
example : Manifest := { bundle := app "web" "prod" ++ app "api" "prod" ++ app "web" "staging" }

example : Manifest := { bundle := app "web" .default ++ app "dns" .kubeSystem }

def team := Namespace.object "prod" { "team" := "web" }

def withNamespace : Manifest := { bundle := app "web" "prod" ++ ⟨[team]⟩ }

#guard (toJson (Namespace.object "prod")).compress == "{\"apiVersion\":\"v1\",\"kind\":\"Namespace\",\"metadata\":{\"name\":\"prod\"}}"
#guard (withNamespace.ordered.map (·.id.gvk.kind)).take 2 == ["Namespace", "ConfigMap"]
#guard withNamespace.toYaml.startsWith "apiVersion: v1\nkind: Namespace\nmetadata:\n  labels:\n    team: web\n  name: prod\n"

end Tests.Bundle
