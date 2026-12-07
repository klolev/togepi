import Togepi
open Togepi

namespace Tests.Dependencies

def cilium : Dependencies where
  entries := {
    "cilium" := { version := "~1.20", source := .helm "https://helm.cilium.io/" "cilium" },
    "cilium-crds" := {
      version := .follows "cilium" (·.appVersion)
      source := .url fun resolved =>
        let base := s!"https://raw.githubusercontent.com/cilium/cilium/refs/tags/v{resolved.version}/pkg/k8s/apis/cilium.io/client/crds"
        [s!"{base}/v2alpha1/ciliuml2announcementpolicies.yaml", s!"{base}/v2/ciliumloadbalancerippools.yaml"] },
    "capi-controlplane-talos" := {
      version := "v0.6.0-alpha.0"
      source := .github "siderolabs/cluster-api-control-plane-provider-talos" "control-plane-components.yaml"
      substituteVars := true } }

#guard cilium.entries.keys == ["cilium", "cilium-crds", "capi-controlplane-talos"]

def ciliumGroup (version : String) : KeyMap Dependency := {
  "cilium" := { version := version, source := .helm "https://helm.cilium.io/" "cilium" },
  "cilium-crds" := {
    version := .follows "cilium" (·.appVersion)
    source := .url fun resolved => [s!"https://raw.githubusercontent.com/cilium/cilium/refs/tags/v{resolved.version}/pkg/k8s/apis/cilium.io/client/crds/v2/ciliumloadbalancerippools.yaml"] } }

def talos : KeyMap Dependency := {
  "capi-controlplane-talos" := {
    version := "v0.6.0-alpha.0"
    source := .github "siderolabs/cluster-api-control-plane-provider-talos" "control-plane-components.yaml"
    substituteVars := true } }

def grouped : Dependencies where
  entries := (ciliumGroup "~1.20").append talos

#guard grouped.entries.keys == ["cilium", "cilium-crds", "capi-controlplane-talos"]

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: cilium, cilium-crds
-/
#guard_msgs in
example : Dependencies where
  entries := (ciliumGroup "~1.20").append (ciliumGroup "1.19.0")

/--
error: could not synthesize default value for field 'declared' of 'Togepi.Dependencies' using tactics
---
error: dependencies follow undeclared dependencies: cilium
-/
#guard_msgs in
example : Dependencies where
  entries := { "cilium-crds" := { version := .follows "cilium", source := .url fun _ => [] } }

/--
error: could not synthesize default value for field 'acyclic' of 'Togepi.Dependencies' using tactics
---
error: dependency versions follow each other in a cycle: a, b
-/
#guard_msgs in
example : Dependencies where
  entries := {
    "a" := { version := .follows "b", source := .helm "https://example.com" "a" },
    "b" := { version := .follows "a", source := .helm "https://example.com" "b" },
    "c" := { version := "1.0.0", source := .helm "https://example.com" "c" } }

/--
error: could not synthesize default value for field 'pinnedUrls' of 'Togepi.Dependencies' using tactics
---
error: url dependencies need an exact version or must follow another dependency: crds
-/
#guard_msgs in
example : Dependencies where
  entries := { "crds" := { version := "~1.20", source := .url fun v => [s!"https://example.com/{v.version}.yaml"] } }

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: cilium
-/
#guard_msgs in
example : Dependencies where
  entries := {
    "cilium" := { version := "~1.20", source := .helm "https://helm.cilium.io/" "cilium" },
    "cilium" := { version := "1.20.4", source := .url fun _ => [] } }

/--
error: could not synthesize default value for field 'validVersions' of 'Togepi.Dependencies' using tactics
---
error: invalid version constraints: a (~foo), b (1.2.3.4)
-/
#guard_msgs in
example : Dependencies where
  entries := {
    "a" := { version := "~foo", source := .helm "https://example.com" "a" },
    "b" := { version := "1.2.3.4", source := .helm "https://example.com" "b" },
    "c" := { version := "nightly", source := .url fun _ => [] } }

end Tests.Dependencies
