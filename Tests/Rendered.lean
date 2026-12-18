import Togepi
import Togepi.Helm
import Togepi.Core.YamlParse
open Lean Togepi

namespace Tests.Rendered

def chart : Helm.Packaged where
  package := return { name := "any", metadata := json% { "Name": "any" }, values := .null
                      templates := [("templates/all.yaml", (← Template.parse "{{ range .Values.objects }}\n---\n{{ toYaml . }}\n{{ end }}").nodes)] }
  schemas := .load "[]"
  lookup := false

def object (kind name : String) (spec : Json) : Json :=
  json% { "apiVersion": $(if kind == "Service" || kind == "PersistentVolumeClaim" || kind == "Pod" then "v1" else "apps/v1"),
          "kind": $kind, "metadata": { "name": $name }, "spec": $spec }

def workload (kind name : String) (pod : Json) (replicas : Nat := 1) : Json :=
  let spec := json% { "template": { "metadata": { "labels": { "app": $name } }, "spec": $pod } }
  object kind name (if kind == "DaemonSet" then spec else spec.setObjVal! "replicas" replicas)

def running (container : Json) (pod : Json := json% {}) : Json :=
  pod.setObjVal! "containers" (json% [$(container.setObjVal! "name" "main")])

def claiming (claim : String) (pod : Json := json% {}) : Json :=
  running (json% {}) (pod.setObjVal! "volumes" (json% [{ "name": "data", "persistentVolumeClaim": { "claimName": $claim } }]))

def claim (mode : String) : Json := object "PersistentVolumeClaim" "data" (json% { "accessModes": [$mode] })

def service (ports : Json) (app := "web") : Json := object "Service" "web" (json% { "selector": { "app": $app }, "ports": $ports })

def release (objects : List Json) : Namespaced Unit := chart.release (json% { "objects": $objects }) "any" {}

def problems (builder : Builder Unit) : List String :=
  Bundle.problems [] builder.bundle.objects

def rendered (objects : List Json) : List String := problems (namespaced "apps" (release objects))

#guard rendered [workload "Deployment" "web" (running (json% { "env": [{ "name": "A" }, { "name": "A" }] }))] ==
  ["Deployment apps/web: spec.template.spec.containers[0].env has more than one entry with name A"]
#guard rendered [workload "Deployment" "web" (running (json% { "ports": [{ "containerPort": 1 }, { "containerPort": 1, "protocol": "TCP" }] }))] ==
  ["Deployment apps/web: spec.template.spec.containers[0].ports has more than one entry with containerPort 1 and protocol TCP"]
#guard rendered [workload "Deployment" "web" (running (json% { "ports": [{ "containerPort": 1 }, { "containerPort": 1, "protocol": "UDP" }] }))] == []
#guard rendered [workload "Deployment" "web" (running (json% { "ports": [{ "containerPort": 1, "name": "a" }, { "containerPort": 2, "name": "a" }] }))] ==
  ["Deployment apps/web: container main has more than one port named a"]
#guard rendered [workload "Deployment" "web" (running (json% { "volumeMounts": [{ "name": "ghost", "mountPath": "/x" }] }))] ==
  ["Deployment apps/web: container main mounts volume ghost, which the pod doesn't have"]
#guard rendered [workload "Deployment" "web" (running (json% {}) (json% { "initContainers": [{ "name": "main" }] }))] ==
  ["Deployment apps/web: more than one container is named main"]
#guard rendered [object "StatefulSet" "web" (json% { "volumeClaimTemplates": [{ "metadata": { "name": "data" } }], "template": { "spec": $(
  running (json% { "volumeMounts": [{ "name": "data", "mountPath": "/x" }] })) } })] == []

def web : Json := workload "Deployment" "web" (running (json% { "ports": [{ "name": "http", "containerPort": 80 }] }))
#guard rendered [web, service (json% [{ "port": 80, "targetPort": "http" }])] == []
#guard rendered [web, service (json% [{ "port": 80, "targetPort": 8080 }])] == []
#guard rendered [web, service (json% [{ "port": 80, "targetPort": "metrics" }]) (app := "elsewhere")] == []
#guard rendered [web, service (json% [{ "port": 80, "targetPort": "metrics" }])] ==
  ["Service apps/web: targets port metrics, which no container of Deployment apps/web exposes"]
#guard rendered [web, service (json% [{ "port": 80, "targetPort": "http", "protocol": "UDP" }])] ==
  ["Service apps/web: targets port http, which no container of Deployment apps/web exposes"]
#guard rendered [service (json% [{ "port": 1 }, { "port": 2 }])] == ["Service apps/web: every port needs a name when there are several"]

#guard rendered [claim "ReadWriteOnce", workload "Deployment" "a" (claiming "data"), workload "Deployment" "b" (claiming "data")] ==
  ["ReadWriteOnce claim PersistentVolumeClaim apps/data is mounted by more than one workload: Deployment apps/a, Deployment apps/b"]
#guard rendered [claim "ReadWriteMany", workload "Deployment" "a" (claiming "data"), workload "Deployment" "b" (claiming "data")] == []
#guard rendered [workload "Deployment" "a" (claiming "data"), workload "Deployment" "b" (claiming "data")] == []
#guard rendered [claim "ReadWriteOnce", workload "Deployment" "a" (claiming "data") (replicas := 2)] ==
  ["ReadWriteOnce claim PersistentVolumeClaim apps/data is mounted by more than one pod: Deployment apps/a"]
#guard rendered [claim "ReadWriteOnce", workload "DaemonSet" "a" (claiming "data")] ==
  ["ReadWriteOnce claim PersistentVolumeClaim apps/data is mounted by more than one pod: DaemonSet apps/a"]
#guard rendered [claim "ReadWriteOnce", workload "Deployment" "a" (claiming "data"), workload "Deployment" "b" (claiming "data"
  (json% { "affinity": { "podAffinity": { "requiredDuringSchedulingIgnoredDuringExecution": [{ "topologyKey": "kubernetes.io/hostname" }] } } }))] == []

def data (ns : Namespace) : Object PersistentVolumeClaim ns := { metadata.name := "data", body.storage := "1Gi" }
def own (ns : Namespace) : Object (Deployment StringMap []) ns :=
  { metadata.name := "own"
    body := {
      labels := { "app" := "own" }
      strategy := .recreate
      spec := { containers := { "worker" := { image := "worker", volumeMounts := { "/data" := Volume.claim (data ns) } } } } } }

#guard problems (namespaced "apps" fun ns => ado
    data ns
    own ns
    release [workload "Deployment" "chart" (claiming "data")] ns) ==
  ["ReadWriteOnce claim PersistentVolumeClaim apps/data is mounted by more than one workload: Deployment apps/own, Deployment apps/chart"]

def privileged : List Json := [workload "DaemonSet" "agent" (running (json% { "securityContext": { "privileged": true } }) (json% { "hostNetwork": true }))]

#guard rendered privileged == []
#guard problems (namespaced "apps" (podSecurity := { enforce := .privileged }) (release privileged)) == []
#guard problems (namespaced "apps" (podSecurity := { enforce := .baseline }) (release privileged)) ==
  ["DaemonSet apps/agent: the pod must not set hostNetwork: true (namespace apps enforces baseline)",
   "DaemonSet apps/agent: container main must not be privileged (namespace apps enforces baseline)"]
#guard rendered [json% { "apiVersion": "v1", "kind": "Namespace", "metadata": { "name": "made", "labels": { "pod-security.kubernetes.io/enforce": "baseline" } } },
    (privileged.headD .null).setObjVal! "metadata" (json% { "name": "agent", "namespace": "made" })] ==
  ["DaemonSet made/agent: the pod must not set hostNetwork: true (namespace made enforces baseline)",
   "DaemonSet made/agent: container main must not be privileged (namespace made enforces baseline)"]

def handWritten : List (PodSpec [] "apps") :=
  let flags := [none, some true, some false]
  flags.flatMap fun hostUsers => flags.flatMap fun podRoot => flags.flatMap fun root =>
  [none, some SeccompProfile.unconfined, some .runtimeDefault].flatMap fun seccompProfile =>
  [none, some 0, some 5].flatMap fun runAsUser => [none, some true].flatMap fun privileged =>
  [({} : Capabilities), { drop := ["ALL"], add := ["SYS_ADMIN"] }, { drop := ["ALL"], add := ["NET_BIND_SERVICE"] }].map fun capabilities =>
    { containers := { "main" := { image := "x", securityContext := {
        runAsNonRoot := root, runAsUser, privileged, capabilities, allowPrivilegeEscalation := some false } } }
      hostUsers, securityContext := { runAsNonRoot := podRoot, seccompProfile } }

#guard handWritten.all fun spec => spec.security.violations == (⟨.null, .null, toJson spec⟩ : Rendered.Pod).security.violations

def restricted (pod : PodSecurityContext) (container : SecurityContext) (hostUsers : Option Bool := none) : List String :=
  let spec : PodSpec [] "apps" :=
    { containers := { "main" := { image := "x", securityContext :=
        { container with allowPrivilegeEscalation := some false, capabilities := { drop := ["ALL"] }, seccompProfile := some .runtimeDefault } } }
      securityContext := pod, hostUsers }
  spec.security.violations.map (·.2)

#guard restricted { runAsNonRoot := some true } {} == []
#guard restricted { runAsNonRoot := some false } { runAsNonRoot := some true } == ["the pod must not set runAsNonRoot: false"]
#guard restricted {} { runAsUser := some 0 } (hostUsers := some false) == []

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Deployment apps/web: container main mounts volume ghost, which the pod doesn't have
-/
#guard_msgs in
example : Manifest := .of (namespaced "apps" (release [workload "Deployment" "web"
  (running (json% { "volumeMounts": [{ "name": "ghost", "mountPath": "/x" }] }))]))

example : Manifest := .of (namespaced "apps" (podSecurity := { enforce := .privileged }) (release (web :: claim "ReadWriteOnce" :: privileged)))

end Tests.Rendered
