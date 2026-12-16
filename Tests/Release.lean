import Tests.Read
import Togepi.Helm
open Lean Togepi

namespace Tests.Release

def source : String := r#"{{ if eq .Values.name "" }}{{ fail "name is required" }}{{ end }}
apiVersion: apps/v1
kind: Deployment
metadata:
  name: {{ .Release.Name }}-{{ .Values.name }}
spec:
  replicas: {{ .Values.replicas }}
---
apiVersion: v1
kind: Secret
metadata:
  name: {{ .Release.Name }}-login
stringData:
  password: {{ randAlphaNum 10 | quote }}
---
apiVersion: rbac.authorization.k8s.io/v1
kind: ClusterRole
metadata:
  name: {{ .Release.Namespace }}-{{ .Release.Name }}"#

def chart : Helm.Packaged where
  package := return { name := "gizmo", metadata := json% { "Name": "gizmo" }, values := json% { "name": "web", "replicas": 1 }
                      templates := [("templates/all.yaml", (← Template.parse source).nodes)] }
  schemas := .load "[]"
  lookup := false

def release (values : Json := .null) (name : String := "gizmo") : Namespaced Unit := chart.release values name {}

def app (replicas : Nat) : Builder Unit := namespaced "apps" (release (json% { "replicas": $replicas }))

def manifest : Manifest := .of ado
  app 2
  namespaced "other" (release (json% { "name": "api" }) (name := "second"))

#guard manifest.bundle.objects.map (toString ·.id) == ["Namespace apps", "Deployment apps/gizmo-web", "Secret apps/gizmo-login",
  "ClusterRole apps-gizmo", "Namespace other", "Deployment other/second-api", "Secret other/second-login", "ClusterRole other-second"]

#guard manifest.bundle.objects.filterMap (fun o => o.chart.map fun chart => (toString o.id, chart.release)) ==
  [("Secret apps/gizmo-login", "gizmo"), ("Secret other/second-login", "second")]

#guard Helm.overlaid (json% { "a": { "b": 1, "c": 2 }, "d": [1] }) (json% { "a": { "b": "x" }, "d": null, "e": true })
  == json% { "a": { "b": "x", "c": 2 }, "d": null, "e": true }

def besideRead : Manifest := .of ado
  cluster Tests.Read.mgmt ado
    namespaced "tenants" (config "capi")
    app 1
    cluster Tests.Read.tenantA (via := Tests.Read.tenantConnection) ado
      app 3
      let node ← Tests.Read.mgmt.read Tests.Read.rookNode
      Tests.Read.mirrored node

#guard besideRead.bundle.objects.length == 10

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
gizmo/templates/all.yaml: name is required
-/
#guard_msgs in
example : Manifest := .of (namespaced "apps" (release (json% { "name": "" })))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Deployment apps/gizmo-web: spec.replicas should be an integer, not "two"
-/
#guard_msgs in
example : Manifest := .of (namespaced "apps" (release (json% { "replicas": "two" })))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
namespace apps is declared more than once
duplicate object Deployment apps/gizmo-web
duplicate object Secret apps/gizmo-login
duplicate object ClusterRole apps-gizmo
-/
#guard_msgs in
example : Manifest := .of ado
  app 1
  app 2

end Tests.Release
