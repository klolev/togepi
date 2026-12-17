import Togepi.Values
import Tests.Generated.Gadget
open Lean Togepi

namespace Tests.Values

open Generated.Gadget

#guard toJson ({
    replicas := 2
    port := 8080
    mode := .safe
    arguments := some []
    cache := { enabled := false, size := "2Gi" }
    metrics := { port := 9090 }
    resources := json% { "limits": { "cpu": 1 } } } : Values)
  == json% {
    "replicas": 2, "port": 8080, "mode": "safe", "arguments": [], "cache": { "enabled": false, "size": "2Gi" },
    "metrics": { "port": 9090 }, "resources": { "limits": { "cpu": 1 } } }

/-- error: `neverRead` is not a field of structure `Values` -/
#guard_msgs in
example : Values := { neverRead := true }

/-- error: `repositry` is not a field of structure `ValuesImage` -/
#guard_msgs in
example : Values := { image := { repositry := "gadget" } }

/--
error: Type mismatch
  "two"
has type
  String
but is expected to have type
  Option Int
-/
#guard_msgs in
example : Values := { replicas := "two" }

def reads (source : String) : Except String (List String) := do
  let { shape, .. } ← Reader.readPackage { name := "", metadata := .null, templates := [("", (← Template.parse source).nodes)], definitions := (← Template.parse source).definitions }
  return shape.fields.map (·.1)

#guard (reads "{{- if .Values.a -}} x {{- else with .Values.b }}{{ . }}{{ else }}{{ .Values.c }}{{ end }}").toOption == some ["a", "b", "c"]
#guard (reads "{{ $x := .Values }}{{ range $i, $e := list 1 -2 'c' `}}` }}{{ $x.a }}{{ $.Values.b }}{{ end }}").toOption == some ["a", "b"]
#guard (reads "{{ (.Values | default dict).a }}{{ dig \"b\" \"c\" nil .Values }}{{ get .Values (\"d\") }}").toOption == some ["a", "b", "d"]
#guard (reads "{{ define \"loop\" }}{{ .Values.a }}{{ include \"loop\" . }}{{ end }}{{ template \"loop\" . }}").toOption == some ["a"]
#guard (reads "{{ if .Values.a }}").toOption == none
#guard (reads "{{ .Values.a ").toOption == none

def schemas : Schemas := .load "[]"

def opened (source : String) : Option (List Bool) := do
  let parsed ← (Template.parse source).toOption
  let { shape, .. } ← (Reader.readPackage { name := "", metadata := .null, templates := [("", parsed.nodes)] }).toOption
  return shape.fields.map (·.2.opened)

#guard opened "{{ index .Values.server .mode }}{{ .Values.server.enabled }}" == some [false]
#guard opened "{{ index .Values.ports .name }}" == some [true]
#guard opened "{{ range .Values.ports }}{{ end }}{{ .Values.ports.http }}" == some [true]

/-- Values that stay untyped are left out. -/
def typesOf (source : String) (values : Json := .null) : Except String (List (String × String)) := do
  let parsed ← Template.parse source
  let package : Helm.Package := { name := "", metadata := .null, values, templates := [("", parsed.nodes)], definitions := parsed.definitions }
  let { shape, pages } ← Reader.readPackage package
  let schema := Values.inferred schemas package pages shape .null
  let emitAll : Codegen.GenM (List (String × String)) := (Values.known schema).mapM fun (name, schema) => do
    return (name, (← Codegen.fieldType "" name schema "").type)
  return (emitAll.run {}).1

def deployment (template : String) (values : Json := .null) : List (String × String) :=
  match typesOf s!"apiVersion: apps/v1\nkind: Deployment\nspec:\n  template:\n    spec:\n{template}" values with
  | .ok types => types.map fun (name, type) => (name, type.replace "Vendor.Kubernetes." "")
  | .error message => [("error", message)]

#guard deployment "      tolerations:\n        {{- toYaml .Values.a | nindent 8 }}" == [("a", "List Toleration")]
#guard deployment "      tolerations:\n      {{- toYaml .Values.a | nindent 6 }}" == [("a", "List Toleration")]
#guard deployment "      tolerations:\n      - key: x\n      {{- toYaml .Values.a | nindent 6 }}" == [("a", "List Toleration")]
#guard deployment "      affinity: {{ toYaml .Values.a | nindent 8 }}" == [("a", "Affinity")]
#guard deployment "      {{- with .Values.a }}\n      securityContext:\n{{ toYaml . | indent 8 }}\n      {{- end }}" == [("a", "PodSecurityContext")]
#guard deployment "      containers:\n        - name: x\n          resources:\n            {{- toYaml .Values.a | nindent 12 }}" == [("a", "ResourceRequirements")]
#guard deployment "      nodeSelector:\n        {{- range $key, $value := .Values.a }}\n        {{ $key }}: {{ $value | quote }}\n        {{- end }}"
  == [("a", "KeyMap String")]
#guard deployment "      {{- if .Values.b }}\n      nodeSelector:\n        {{- toYaml .Values.b | nindent 8 }}\n      {{- else -}}\n      # none\n      {{- end }}"
  == [("b", "KeyMap String")]
#guard deployment "      containers:\n        - args:\n            {{- range .Values.a }}\n            - {{ . }}\n            {{- end }}" == [("a", "List String")]
#guard deployment "      hostNetwork: {{ .Values.a }}" == [("a", "Bool")]
#guard deployment "      terminationGracePeriodSeconds: {{ .Values.a }}" (json% { "a": false }) == [("a", "Int")]
#guard deployment "      containers:\n        - image: {{ .Values.a }}:{{ .Values.b }}" (json% { "a": "x", "b": null }) == [("a", "String"), ("b", "Scalar")]
#guard deployment "      containers:\n        - env:\n            - value: {{ .Values.a | quote }}\n              name: \"{{ .Values.b }}\"" (json% { "a": true, "b": 2 })
  == [("a", "Bool"), ("b", "Int")]
#guard deployment "      serviceAccountName: {{ .Values.a }}{{ if .Values.b }}x{{ end }}" (json% { "b": true }) == [("a", "Scalar"), ("b", "Bool")]

#guard (typesOf "kind: {{ .Values.kind }}\napiVersion: apps/v1\nspec:\n  replicas: {{ .Values.a }}\n  updateStrategy:\n    {{- toYaml .Values.b | nindent 4 }}"
  (json% { "kind": "StatefulSet" })).toOption ==
  some [("a", "Int"), ("b", "Vendor.Kubernetes.StatefulSetUpdateStrategy"), ("kind", "String")]
#guard (typesOf "{{ if .Values.x }}\nkind: DaemonSet\n{{ else }}\nkind: Deployment\n{{ end }}\napiVersion: apps/v1\nspec:\n  replicas: {{ .Values.a }}").toOption.bind (·.lookup "a") == some "Int"
#guard (typesOf "apiVersion: v1\nkind: ConfigMap\ndata:\n  x: |\n    {{- toYaml .Values.a | nindent 4 }}\n  y: {{ toJson .Values.b | quote }}"
  (json% { "a": {}, "b": [] })).toOption == some [("b", "List Json")]
#guard (typesOf "{{ range .Values.a }}\n---\n{{ if kindIs \"string\" . }}{{ tpl . $ }}{{ else }}{{ toYaml . }}{{ end }}\n{{ end }}" (json% { "a": [] })).toOption
  == some [("a", "List Json")]

#guard deployment "      imagePullSecrets: {{ toYaml .Values.a | nindent 8 }}\n---\napiVersion: v1\nkind: ServiceAccount\nimagePullSecrets: {{ toYaml .Values.a | nindent 2 }}"
  == [("a", "List LocalObjectReference")]
#guard deployment "      containers:\n        - imagePullPolicy: {{ .Values.a }}\n          image: {{ .Values.b }}:{{ .Values.a }}" (json% { "a": "Always" })
  == [("a", "A"), ("b", "Scalar")]
#guard deployment "      containers:\n        - imagePullPolicy: {{ .Values.a }}" (json% { "a": "sometimes" }) == [("a", "String")]

def typesSource : String := schemas.typesModule ["io.k8s.api.core.v1.Toleration"]
#guard typesSource.contains "inductive TolerationOperator where\n  | Equal\n  | Exists"
#guard (typesSource.splitOn "structure Toleration where").length == 2
#guard ((schemas.ordered schemas.definitionNames ["io.k8s.api.core.v1.Container"]).getLast?.map (·.1)) == some "io.k8s.api.core.v1.Container"

end Tests.Values
