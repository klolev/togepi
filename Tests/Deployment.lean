import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Deployment

def web (ns : Namespace) :=
  Object.of (Deployment AppLabels _) ns
  { metadata := { name := "web" }
    body :=
      { replicas := 3
        labels := { app := "web", tier := "frontend" }
        selector := some [.app]
        spec :=
          { containers := {
              "web" := { image := "nginx", ports := { "http" := 80 } },
              "exporter" := { image := "exporter", ports := { "metrics" := 9090 } } } } } }

def service (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }
    body := { selector := (web ns).selector, ports := [{ target := "http" }, { target := "metrics", port := some 9100 }] } }

example (ns : Namespace) : Object (Deployment AppLabels ["http", "metrics"]) ns := web ns

#guard (toJson (web "prod")).compress ==
  "{\"apiVersion\":\"apps/v1\",\"kind\":\"Deployment\",\"metadata\":{\"name\":\"web\",\"namespace\":\"prod\"},\"spec\":{\"replicas\":3,\"selector\":{\"matchLabels\":{\"app.kubernetes.io/name\":\"web\"}},\"template\":{\"metadata\":{\"labels\":{\"app.kubernetes.io/name\":\"web\",\"tier\":\"frontend\"}},\"spec\":{\"containers\":[{\"image\":\"nginx\",\"name\":\"web\",\"ports\":[{\"containerPort\":80,\"name\":\"http\"}]},{\"image\":\"exporter\",\"name\":\"exporter\",\"ports\":[{\"containerPort\":9090,\"name\":\"metrics\"}]}]}}}}"
#guard (toJson (service "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Service\",\"metadata\":{\"name\":\"web\",\"namespace\":\"prod\"},\"spec\":{\"ports\":[{\"name\":\"http\",\"port\":80,\"targetPort\":\"http\"},{\"name\":\"metrics\",\"port\":9100,\"targetPort\":\"metrics\"}],\"selector\":{\"app.kubernetes.io/name\":\"web\"}}}"

def allLabels : Object (Deployment AppLabels []) "prod" :=
  { metadata := { name := "all" }, body := { labels := { app := "web", tier := "x" }, spec := { containers := {} } } }

#guard (toJson (allLabels.selector)).compress ==
  "{\"matchLabels\":{\"app.kubernetes.io/name\":\"web\",\"tier\":\"x\"}}"

def httpService [Keys L] (d : Object (Deployment L ports) ns) (exposed : "http" ∈ ports := by port_exposed) :
    Object Service ns :=
  { metadata := { name := d.metadata.name }, body := { selector := d.selector, ports := [{ target := "http", exposed }] } }

example (ns : Namespace) : Object Service ns := httpService (web ns)

/--
error: could not synthesize default value for parameter 'exposed' using tactics
---
error: port http is not exposed; there are no exposed ports
-/
#guard_msgs in
example : Object Service "prod" := httpService allLabels

/--
error: could not synthesize default value for field 'exposed' of 'Togepi.ServicePort' using tactics
---
error: port grpc is not exposed; exposed ports: http, metrics
-/
#guard_msgs in
example (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }, body := { selector := (web ns).selector, ports := [{ target := "grpc" }] } }

/--
error: Type mismatch
  (web "default").selector
has type
  Selector ["http", "metrics"] "default"
but is expected to have type
  (exposedPorts : List String) × Selector exposedPorts ns
-/
#guard_msgs in
example (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }, body := { selector := (web "default").selector, ports := [] } }

/--
error: could not synthesize default value for field 'portsMatch' of 'Togepi.PodSpec' using tactics
---
error: containers expose ports missing from the declared port list: admin
-/
#guard_msgs in
example (ns : Namespace) : PodSpec ["http"] ns :=
  { containers := { "web" := { image := "nginx", ports := { "http" := 80, "admin" := 8000 } } } }

/--
error: could not synthesize default value for field 'portsMatch' of 'Togepi.PodSpec' using tactics
---
error: declared ports that no container exposes: metrics
-/
#guard_msgs in
example (ns : Namespace) : PodSpec ["http", "metrics"] ns :=
  { containers := { "web" := { image := "nginx", ports := { "http" := 80 } } } }

/--
error: Unknown constant `Togepi.Keys.Key.name`

Note: Inferred this name from the expected resulting type of `.name`:
  Keys.Key AppLabels
---
error: Unknown constant `Tests.AppLabels.Key.name`

Note: Inferred this name from the expected resulting type of `.name`:
  Keys.Key AppLabels
-/
#guard_msgs in
example : Object (Deployment AppLabels []) "prod" :=
  { metadata := { name := "web" }
    body := { labels := { app := "web", tier := "x" }, selector := some [.name], spec := { containers := {} } } }

/--
error: could not synthesize default value for field 'distinctPorts' of 'Togepi.PodSpec' using tactics
---
error: port names used more than once: http
-/
#guard_msgs in
example (ns : Namespace) : PodSpec ["http"] ns :=
  { containers := {
      "web" := { image := "nginx", ports := { "http" := 80 } },
      "proxy" := { image := "envoy", ports := { "http" := 8080 } } } }

#guard ["http", "metrics-9", "a"].all validPortName
#guard ["metricsPort", "-x", "x-", "a--b", "123", "abcdefghijklmnop", ""].all (!validPortName ·)

/--
error: could not synthesize default value for field 'portsMatch' of 'Togepi.PodSpec' using tactics
---
error: invalid port names (1-15 lowercase letters, digits or single '-', with at least one letter): metricsPort
-/
#guard_msgs in
example (ns : Namespace) : PodSpec ["metricsPort"] ns :=
  { containers := { "web" := { image := "nginx", ports := { "metricsPort" := 9090 } } } }

/--
error: could not synthesize default value for field 'distinctPorts' of 'Togepi.PodSpec' using tactics
---
error: port 80 is used by more than one port: http, admin
-/
#guard_msgs in
example (ns : Namespace) : PodSpec ["http", "admin"] ns :=
  { containers := {
      "web" := { image := "nginx", ports := { "http" := 80 } },
      "admin" := { image := "admin", ports := { "admin" := 80 } } } }

/--
error: could not synthesize default value for field 'distinctPorts' of 'Togepi.PodSpec' using tactics
---
error: port 80 is used by more than one port: http, alt
-/
#guard_msgs in
example (ns : Namespace) : PodSpec ["http", "alt"] ns :=
  { containers := { "web" := { image := "nginx", ports := { "http" := 80, "alt" := 80 } } } }

/--
error: could not synthesize default value for field 'distinctPorts' of 'Togepi.Service' using tactics
---
error: port names used more than once: http
-/
#guard_msgs in
example (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }, body := { selector := (web ns).selector, ports := [{ target := "http" }, { target := "http" }] } }

/--
error: could not synthesize default value for field 'distinctPorts' of 'Togepi.Service' using tactics
---
error: port 80 is used by more than one port: http, metrics
-/
#guard_msgs in
example (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }
    body := { selector := (web ns).selector, ports := [{ target := "http" }, { target := "metrics", port := some 80 }] } }

example (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }
    body := { selector := (web ns).selector, ports := [{ target := "http", port := some 8080 }, { target := "metrics", port := some 80 }] } }

end Tests.Deployment

namespace Tests.Deployment

def staged : Manifest := .of ado
  cluster "eu" ado
    role
    namespaced "web" ado
      config "web"
      awaitReady
      web
  awaitReady
  cluster "us" ado
    namespaced "web" web

#guard staged.expected.map (fun o => (toString o.id, o.stage)) ==
  [ ("Namespace web", 0), ("ConfigMap web/web-config", 0), ("ClusterRole reader", 0)
  , ("Namespace web", 1), ("Deployment web/web", 1), ("Deployment web/web", 1) ]
#guard staged.bundle.objects.map (·.readyCheck?) ==
  [none, some (.jsonPath "{.status.phase}" "Active"), none, some .rollout, some (.jsonPath "{.status.phase}" "Active"), some .rollout]

end Tests.Deployment

namespace Tests.Deployment

def operator : Bundle := .of ado
  role
  namespaced "operators" (app "operator")

def dependent : Manifest := .of ado
  operator
  namespaced "web" ado
    config "web"
    awaitReady (config "web")
    web
  awaitReady operator
  namespaced "api" (app "api")

def dependencies (name : String) : List String :=
  ((dependent.bundle.objects.find? (toString ·.id == name)).map (·.dependsOn.map toString)).getD []

#guard dependencies "Deployment web/web" == ["ConfigMap web/web-config"]
#guard dependencies "Namespace web" == []
#guard dependencies "Pod api/api" == ["ClusterRole reader", "Namespace operators", "ConfigMap operators/operator-config", "Pod operators/operator"]
#guard dependencies "Pod operators/operator" == []

end Tests.Deployment

namespace Tests.Deployment

def foundations : Builder Unit := ado
  role
  namespaced "operators" (app "operator")

def layered : Manifest := .of ado
  cluster "mgmt" ado
    foundations
    awaitReady role
    namespaced "api" (app "api")

def single : Manifest := .of ado
  foundations
  awaitReady role
  namespaced "api" (app "api")

def plain : Manifest := .of ado
  foundations
  namespaced "api" (app "api")

#guard [layered, single].all fun m => (m.bundle.objects.find? (toString ·.id == "Pod api/api")).any
  (·.dependsOn.map toString == ["ClusterRole reader"])
#guard plain.bundle.objects.all (·.dependsOn.isEmpty)

def nodePorts (port : Nat) (ns : Namespace) : Object Service ns :=
  { metadata.name := "web", body := { selector := (web ns).selector, ports := [{ target := "http", nodePort := some port }] } }

#guard ((toJson (nodePorts 30080 "prod")).getObjValD "spec").compress ==
  "{\"ports\":[{\"name\":\"http\",\"nodePort\":30080,\"port\":80,\"targetPort\":\"http\"}],\"selector\":{\"app.kubernetes.io/name\":\"web\"},\"type\":\"NodePort\"}"

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Service prod/web: port http: nodePort 8080 is outside 30000-32767
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" (nodePorts 8080))

end Tests.Deployment
