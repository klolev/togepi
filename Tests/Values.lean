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
  let shape ← Reader.shapeOf { name := "", metadata := .null, templates := [("", (← Template.parse source).nodes)], definitions := (← Template.parse source).definitions }
  return shape.fields.map (·.1)

#guard (reads "{{- if .Values.a -}} x {{- else with .Values.b }}{{ . }}{{ else }}{{ .Values.c }}{{ end }}").toOption == some ["a", "b", "c"]
#guard (reads "{{ $x := .Values }}{{ range $i, $e := list 1 -2 'c' `}}` }}{{ $x.a }}{{ $.Values.b }}{{ end }}").toOption == some ["a", "b"]
#guard (reads "{{ (.Values | default dict).a }}{{ dig \"b\" \"c\" nil .Values }}{{ get .Values (\"d\") }}").toOption == some ["a", "b", "d"]
#guard (reads "{{ define \"loop\" }}{{ .Values.a }}{{ include \"loop\" . }}{{ end }}{{ template \"loop\" . }}").toOption == some ["a"]
#guard (reads "{{ if .Values.a }}").toOption == none
#guard (reads "{{ .Values.a ").toOption == none

end Tests.Values
