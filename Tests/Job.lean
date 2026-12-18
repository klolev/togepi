import Tests.Fixtures
import Togepi.Deployed
open Lean Togepi Togepi.Migration Tests

namespace Tests.Job

def build (ref : String) (ns : Namespace) : Object Job ns :=
  { metadata.name := "build-web"
    body.spec.containers := { "build" := { image := "builder", args := [ref], workingDir := some "/work", resources.requests := { cpu := some "2", memory := some "4Gi" } } } }

def web (ns : Namespace) : Object (Deployment AppLabels []) ns :=
  { metadata.name := "web", body := { labels := { app := "web", tier := "x" }, spec.containers := { "web" := { image := "web" } } } }

#guard ((toJson (build "abc" "prod")).getObjValD "spec").compress ==
  "{\"activeDeadlineSeconds\":3600,\"backoffLimit\":0,\"template\":{\"spec\":{\"containers\":[{\"args\":[\"abc\"],\"image\":\"builder\",\"name\":\"build\",\"resources\":{\"requests\":{\"cpu\":\"2\",\"memory\":\"4Gi\"}},\"workingDir\":\"/work\"}],\"restartPolicy\":\"Never\"}}}"

def built : Manifest := .of (namespaced "prod" ado
  let job := build "abc"
  job
  awaitReady job
  web)

#guard (built.bundle.objects.find? (·.id.name == "web")).map (·.dependsOn.map (·.name)) ==
  some ["build-web"]
#guard (built.bundle.objects.find? (·.id.gvk.kind == "Job")).bind (·.readyCheck?) == some .complete

def rebuilt (deployed desired : String) : List String :=
  match Migration.generate {} (stateOfObjects [build deployed "prod"]) (stateOfObjects [build desired "prod"]) with
  | .ok plan => plan.describe
  | .error problems => problems

#guard rebuilt "abc" "abc" == []
#guard rebuilt "abc" "def" == ["replace Job prod/build-web: spec.template can't change"]

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Job prod/build: container build: requests.memory should be a quantity like 100m or 1Gi, not "4GB"
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" fun ns => ado
  ({ metadata.name := "build", body.spec.containers := { "build" := { image := "b", resources.requests.memory := some "4GB" } } } : Object Job ns))

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Job prod/a-very-long-name-that-is-copied-into-a-label-and-runs-past-the-limit: a Job's name is copied into a label, so it can have at most 63 characters, not 68
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" fun ns => ado
  ({ metadata.name := "a-very-long-name-that-is-copied-into-a-label-and-runs-past-the-limit"
     body.spec.containers := { "build" := { image := "b" } } } : Object Job ns))

def unconfined (ns : Namespace) : Object Job ns :=
  { metadata.name := "unconfined"
    body.spec.containers := { "build" := { image := "b", securityContext := { seccompProfile := some .unconfined, appArmorProfile := some .unconfined } } } }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Job prod/unconfined: container build must not use an Unconfined seccompProfile (namespace prod enforces baseline)
Job prod/unconfined: container build must not use an Unconfined appArmorProfile (namespace prod enforces baseline)
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" (podSecurity := { enforce := .baseline }) unconfined)

example : Manifest := .of (namespaced "builds" (podSecurity := { enforce := .privileged }) unconfined)

end Tests.Job
