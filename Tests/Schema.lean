import Togepi.Schema
import Togepi.Core.YamlParse
open Lean Togepi

namespace Tests.Schema

def crd : Json := ((Yaml.parse r#"
spec:
  group: example.com
  names: {kind: Gear}
  versions:
  - name: v1
    schema:
      openAPIV3Schema:
        type: object
        properties:
          spec:
            type: object
            required: [size, mode]
            properties:
              size: {type: integer}
              mode: {type: string, enum: [fast, safe], default: safe}
              port: {x-kubernetes-int-or-string: true}
              extra: {type: object, x-kubernetes-preserve-unknown-fields: true}
"#).toOption.getD []).headD .null

def problems (object : Json) : Option (List String) := do
  ((← Schemas.builtin.toOption).withDefinitions [crd]).check object

def deployment (spec : Json) : Json := json% {
  "apiVersion": "apps/v1", "kind": "Deployment", "metadata": { "name": "web", "labels": { "app": "web" } }, "spec": $spec }

def container (fields : Json) : Json := deployment (json% { "template": { "spec": { "containers": [$fields] } } })

def gear (spec : Json) : Json := json% {
  "apiVersion": "example.com/v1", "kind": "Gear", "metadata": { "name": "gear" }, "spec": $spec }

#guard problems (deployment (json% { "replicas": 2 })) == some []
#guard problems (deployment (json% { "replicas": $(Json.null) })) == some []
#guard problems (deployment (json% { "replicas": $generatedValue })) == some []
#guard problems (deployment (json% { "replicas": "banana" })) == some ["spec.replicas should be an integer, not \"banana\""]
#guard problems (deployment (json% { "replcas": 2 })) == some ["spec.replcas isn't a known field"]
#guard problems (container (json% { "resources": { "requests": { "cpu": 1, "memory": "1Gi" } } })) == some []
#guard problems (container (json% { "resources": { "requests": "banana" } })) ==
  some ["spec.template.spec.containers[0].resources.requests should be an object, not \"banana\""]
#guard problems (container (json% { "env": [{ "name": "DEBUG", "value": true }] })) ==
  some ["spec.template.spec.containers[0].env[0].value should be a string, not true"]

#guard problems (gear (json% { "size": 1, "port": "http", "extra": { "any": [1] } })) == some []
#guard problems (gear (json% { "mode": "slow", "other": 1 })) ==
  some ["spec.size is missing", "spec.mode should be one of \"fast\", \"safe\", not \"slow\"", "spec.other isn't a known field"]
#guard problems (gear (json% { "size": $(Json.null) })) == some ["spec.size is missing"]
#guard problems (json% { "apiVersion": "example.com/v2", "kind": "Gear", "metadata": { "name": "gear" } }) == none

def limits (cpu : Json) : Json := container (json% { "resources": { "limits": { "cpu": $cpu } } })
#guard ["100m", "1.5", "1e3", "128Mi", " 1"].all fun cpu => problems (limits (.str cpu)) == some []
#guard problems (limits 2) == some []
#guard ["", "lots", "1 Gi", "1GB", "1ki", "Mi", "1e1.5"].all fun cpu => problems (limits (.str cpu)) ==
  some [s!"spec.template.spec.containers[0].resources.limits.cpu should be a quantity like 100m or 1Gi, not \"{cpu}\""]

def tolerating (operator : String) : Json := deployment (json% { "template": { "spec": { "tolerations": [{ "operator": $operator }] } } })
#guard problems (tolerating "Exists") == some []
#guard problems (tolerating "") == some []
#guard problems (tolerating "Exist") ==
  some ["spec.template.spec.tolerations[0].operator should be one of \"Equal\", \"Exists\", \"Gt\", \"Lt\", not \"Exist\""]

end Tests.Schema
