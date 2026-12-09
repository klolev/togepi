import Tests.Pod
open Lean Togepi Tests Tests.Pod

namespace Tests.PodSecurity

def plain (ns : Namespace) : Object (Pod []) ns :=
  { metadata.name := "plain", body.spec.containers := { "app" := { image := "nginx" } } }

def escalating (ns : Namespace) : Object (Pod []) ns :=
  { metadata.name := "escalating"
    body.spec.containers := { "app" := { image := "nginx", securityContext.privileged := some true } } }

def restricted : PodSecurity := { enforce := .restricted, warn := some .restricted }

def compliant : Manifest := .of ado
  kata
  namespaced "apps" (podSecurity := restricted) (labels := { "team" := "home" }) isolated
  namespaced "lenient" (podSecurity := { enforce := .baseline }) plain

#guard (compliant.bundle.objects.find? (toString ·.id == "Namespace apps")).map
    (·.json.getObjValD "metadata" |>.getObjValD "labels" |>.compress) ==
  some "{\"pod-security.kubernetes.io/enforce\":\"restricted\",\"pod-security.kubernetes.io/warn\":\"restricted\",\"team\":\"home\"}"

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Pod apps/plain: container app must set allowPrivilegeEscalation: false (namespace apps enforces restricted)
Pod apps/plain: container app must set runAsNonRoot: true, itself or through the pod (namespace apps enforces restricted)
Pod apps/plain: container app must set seccompProfile to RuntimeDefault or Localhost, itself or through the pod (namespace apps enforces restricted)
Pod apps/plain: container app must drop ALL capabilities (namespace apps enforces restricted)
-/
#guard_msgs in
example : Manifest := .of (namespaced "apps" (podSecurity := restricted) plain)

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Pod apps/escalating: container app must not be privileged (namespace apps enforces baseline)
-/
#guard_msgs in
example : Manifest := .of (namespaced "apps" (podSecurity := { enforce := .baseline }) escalating)

def workers (ns : Namespace) : Object (Deployment StringMap []) ns :=
  { metadata.name := "workers"
    body := { labels := { "app" := "workers" }, spec.containers := { "app" := { image := "nginx" } } } }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Deployment apps/workers: container app must set allowPrivilegeEscalation: false (namespace apps enforces restricted)
Deployment apps/workers: container app must set runAsNonRoot: true, itself or through the pod (namespace apps enforces restricted)
Deployment apps/workers: container app must set seccompProfile to RuntimeDefault or Localhost, itself or through the pod (namespace apps enforces restricted)
Deployment apps/workers: container app must drop ALL capabilities (namespace apps enforces restricted)
-/
#guard_msgs in
example : Manifest := .of (namespaced "apps" (podSecurity := restricted) workers)

def privilegedButAllowed : Manifest := .of (namespaced "storage" (podSecurity := { enforce := .privileged }) escalating)

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
namespace storage: set Pod Security with podSecurity := …, not with labels: pod-security.kubernetes.io/enforce
-/
#guard_msgs in
example : Manifest := .of (namespaced "storage" (labels := { "pod-security.kubernetes.io/enforce" := "privilegd" }) escalating)

end Tests.PodSecurity
