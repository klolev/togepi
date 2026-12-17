import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Pod

def credentials (ns : Namespace) : Object (Secret Credentials) ns :=
  { metadata := { name := "creds" }, body := { data := { password := "hunter2" } } }

def account (ns : Namespace) : Object ServiceAccount ns := { metadata := { name := "web" }, body := {} }

def web (ns : Namespace) : Object (Pod ["http", "metrics"]) ns :=
  let cfg := config "web" ns
  let files := Volume.configMap cfg.ref
  { metadata := { name := "web" }
    body := { spec :=
      { serviceAccount := some (account ns).ref
        containers := {
          "web" := {
            image := "nginx"
            ports := { "http" := 80 }
            env := { "MODE" := "prod", "PASSWORD" := (credentials ns).key .password }
            volumeMounts := { "/etc/web" := files.asReadOnly } },
          "sidecar" := {
            image := "busybox"
            args := ["sleep", "infinity"]
            ports := { "metrics" := 9090 }
            volumeMounts := { "/config" := files } } } } } }

#guard (toJson (web "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Pod\",\"metadata\":{\"name\":\"web\",\"namespace\":\"prod\"},\"spec\":{\"containers\":[{\"env\":[{\"name\":\"MODE\",\"value\":\"prod\"},{\"name\":\"PASSWORD\",\"valueFrom\":{\"secretKeyRef\":{\"key\":\"password\",\"name\":\"creds\"}}}],\"image\":\"nginx\",\"name\":\"web\",\"ports\":[{\"containerPort\":80,\"name\":\"http\"}],\"volumeMounts\":[{\"mountPath\":\"/etc/web\",\"name\":\"cm-web-config\",\"readOnly\":true}]},{\"args\":[\"sleep\",\"infinity\"],\"image\":\"busybox\",\"name\":\"sidecar\",\"ports\":[{\"containerPort\":9090,\"name\":\"metrics\"}],\"volumeMounts\":[{\"mountPath\":\"/config\",\"name\":\"cm-web-config\"}]}],\"serviceAccountName\":\"web\",\"volumes\":[{\"configMap\":{\"name\":\"web-config\"},\"name\":\"cm-web-config\"}]}}"

def kata : Object RuntimeClass () :=
  { metadata.name := "kata", body := { handler := "kata", overhead := { "memory" := "160Mi", "cpu" := "250m" } } }

def isolated (ns : Namespace) : Object (Pod []) ns :=
  { metadata.name := "isolated"
    body.spec := {
      runtimeClass := some kata.ref
      hostUsers := some false
      securityContext := { runAsNonRoot := some true, runAsUser := some 1000, fsGroup := some 1000, seccompProfile := some .runtimeDefault }
      containers := {
        "app" := {
          image := "nginx"
          securityContext := { allowPrivilegeEscalation := some false, readOnlyRootFilesystem := some true
                               capabilities.drop := ["ALL"] } } } } }

#guard (toJson kata).compress ==
  "{\"apiVersion\":\"node.k8s.io/v1\",\"handler\":\"kata\",\"kind\":\"RuntimeClass\",\"metadata\":{\"name\":\"kata\"},\"overhead\":{\"podFixed\":{\"cpu\":\"250m\",\"memory\":\"160Mi\"}}}"
#guard (toJson (isolated "web")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Pod\",\"metadata\":{\"name\":\"isolated\",\"namespace\":\"web\"},\"spec\":{\"containers\":[{\"image\":\"nginx\",\"name\":\"app\",\"securityContext\":{\"allowPrivilegeEscalation\":false,\"capabilities\":{\"drop\":[\"ALL\"]},\"readOnlyRootFilesystem\":true}}],\"hostUsers\":false,\"runtimeClassName\":\"kata\",\"securityContext\":{\"fsGroup\":1000,\"runAsNonRoot\":true,\"runAsUser\":1000,\"seccompProfile\":{\"type\":\"RuntimeDefault\"}}}}"

def isolatedManifest : Manifest := .of ado
  kata
  namespaced "web" isolated

#guard isolatedManifest.expected.map (toString ·.id) == ["Namespace web", "RuntimeClass kata", "Pod web/isolated"]

def binding (ns : Namespace) : Object RoleBinding ns :=
  { metadata := { name := "read" }, body := { role := role.ref, subjects := [⟨"ops", (account "ops").ref⟩] } }

#guard (toJson (binding "prod")).compress ==
  "{\"apiVersion\":\"rbac.authorization.k8s.io/v1\",\"kind\":\"RoleBinding\",\"metadata\":{\"name\":\"read\",\"namespace\":\"prod\"},\"roleRef\":{\"apiGroup\":\"rbac.authorization.k8s.io\",\"kind\":\"ClusterRole\",\"name\":\"reader\"},\"subjects\":[{\"kind\":\"ServiceAccount\",\"name\":\"web\",\"namespace\":\"ops\"}]}"
#guard (toJson role).compress ==
  "{\"apiVersion\":\"rbac.authorization.k8s.io/v1\",\"kind\":\"ClusterRole\",\"metadata\":{\"name\":\"reader\"},\"rules\":[{\"apiGroups\":[\"\"],\"resources\":[\"pods\"],\"verbs\":[\"get\"]}]}"
#guard (toJson (pod "web" (config "web" "prod"))).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Pod\",\"metadata\":{\"name\":\"web\",\"namespace\":\"prod\"},\"spec\":{\"containers\":[{\"env\":[{\"name\":\"LOG_LEVEL\",\"valueFrom\":{\"configMapKeyRef\":{\"key\":\"LOG_LEVEL\",\"name\":\"web-config\"}}}],\"image\":\"nginx\",\"name\":\"web\"}]}}"

/--
error: Application type mismatch: The argument
  (config "web" "default").ref.key AppConfig.Key.logLevel
has type
  KeyRef (ConfigMap AppConfig) "default"
but is expected to have type
  KeyRef ?m.1 ns
in the application
  EnvVar.fromKey ((config "web" "default").ref.key AppConfig.Key.logLevel)
-/
#guard_msgs in
example (ns : Namespace) : EnvVar ns := .fromKey ((config "web" "default").ref.key .logLevel)

/-- error: Unknown constant `Tests.AppConfig.Key.nope` -/
#guard_msgs (substring := true) in
example : Container "prod" := { image := "nginx", env := { "X" := (config "web" "prod").key .nope } }

/--
error: Application type mismatch: The argument
  (config "web" "default").key AppConfig.Key.logLevel
has type
  KeyRef (ConfigMap AppConfig) "default"
but is expected to have type
  EnvVar "prod"
in the application
  ("X", (config "web" "default").key AppConfig.Key.logLevel)
-/
#guard_msgs in
example : Container "prod" := { image := "nginx", env := { "X" := (config "web" "default").key .logLevel } }

/--
error: Application type mismatch: The argument
  (credentials "default").ref
has type
  Reference (Secret Credentials) "default"
but is expected to have type
  Reference (Secret ?m.1) ns
in the application
  Volume.secret (credentials "default").ref
-/
#guard_msgs in
example (ns : Namespace) : Volume ns := .secret (credentials "default").ref

/--
error: Application type mismatch: The argument
  (account "default").ref
has type
  Reference ServiceAccount "default"
but is expected to have type
  Reference ServiceAccount ns
in the application
  some (account "default").ref
-/
#guard_msgs in
example (ns : Namespace) : PodSpec [] ns := { containers := {}, serviceAccount := some (account "default").ref }

/--
error: Application type mismatch: The argument
  (account "prod").ref
has type
  Reference ServiceAccount "prod"
but is expected to have type
  Reference ServiceAccount "ops"
in the application
  ⟨"ops", (account "prod").ref⟩
-/
#guard_msgs in
example : Object RoleBinding "prod" :=
  { metadata := { name := "read" }, body := { role := role.ref, subjects := [⟨"ops", (account "prod").ref⟩] } }

/--
error: Application type mismatch: The argument
  "prod"
has type
  String
but is expected to have type
  Unit
in the application
  @Object Unit ClusterRole "prod"
-/
#guard_msgs in
example : Object ClusterRole "prod" := { metadata := { name := "x" }, body := { rules := [] } }

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: web
-/
#guard_msgs in
example (ns : Namespace) : PodSpec [] ns :=
  { containers := { "web" := { image := "nginx" }, "web" := { image := "busybox" } } }

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: MODE
-/
#guard_msgs in
example : Container "prod" := { image := "nginx", env := { "MODE" := .value "a", "MODE" := .value "b" } }

end Tests.Pod

namespace Tests.Pod

def pathPod : Object (Pod []) "prod" :=
  { metadata.name := "web", body.spec.containers := { "web" := { image := "nginx" } } }

#guard (toJson { pathPod with metadata.name := "web2" }).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Pod\",\"metadata\":{\"name\":\"web2\",\"namespace\":\"prod\"},\"spec\":{\"containers\":[{\"image\":\"nginx\",\"name\":\"web\"}]}}"

end Tests.Pod
