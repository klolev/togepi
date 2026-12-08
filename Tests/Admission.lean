import Togepi.Admission
open Lean Togepi

namespace Tests.Admission

def parse (text : String) : Json := (Json.parse text).toOption.get!

def selector := parse r#"{"matchLabels": {"tier": "web"},
  "matchExpressions": [{"key": "env", "operator": "In", "values": ["prod", "staging"]},
                       {"key": "legacy", "operator": "DoesNotExist"}]}"#

#guard selectorMatches selector [("tier", "web"), ("env", "prod")]
#guard !selectorMatches selector [("tier", "web"), ("env", "dev")]
#guard !selectorMatches selector [("tier", "web"), ("env", "prod"), ("legacy", "yes")]
#guard !selectorMatches selector [("env", "prod")]
#guard selectorMatches .null []
#guard selectorMatches (parse r#"{"matchExpressions": [{"key": "a", "operator": "NotIn", "values": ["x"]}]}"#) []

def certManager := parse r#"{"kind": "ValidatingWebhookConfiguration", "metadata": {"name": "cert-manager-webhook"},
  "webhooks": [{"name": "webhook.cert-manager.io",
    "clientConfig": {"service": {"namespace": "cert-manager", "name": "cert-manager-webhook"}},
    "rules": [{"apiGroups": ["cert-manager.io"], "apiVersions": ["v1"], "operations": ["CREATE", "UPDATE"],
               "resources": ["*/*"]}],
    "namespaceSelector": {"matchExpressions": [{"key": "cert-manager.io/disable-validation", "operator": "NotIn",
                                                "values": ["true"]}]}}]}"#

def kyverno := parse r#"{"kind": "MutatingWebhookConfiguration", "metadata": {"name": "kyverno"},
  "webhooks": [{"name": "mutate.kyverno.svc", "failurePolicy": "Fail",
    "clientConfig": {"service": {"namespace": "kyverno", "name": "kyverno-svc"}},
    "rules": [{"apiGroups": ["apps"], "apiVersions": ["v1"], "operations": ["*"], "resources": ["deployments"],
               "scope": "Namespaced"}],
    "namespaceSelector": {"matchExpressions": [{"key": "kubernetes.io/metadata.name", "operator": "NotIn",
                                                "values": ["kyverno"]}]}},
   {"name": "ignored.kyverno.svc", "failurePolicy": "Ignore",
    "clientConfig": {"service": {"namespace": "kyverno", "name": "kyverno-svc"}},
    "rules": [{"apiGroups": ["*"], "apiVersions": ["*"], "operations": ["*"], "resources": ["*"]}]}]}"#

def certificate : Admitted :=
  { group := "cert-manager.io", resource := "certificates", namespaced := true, labels := [], namespaceLabels := [] }
def deployment (ns : String) : Admitted :=
  { group := "apps", resource := "deployments", namespaced := true, labels := []
    namespaceLabels := [("kubernetes.io/metadata.name", ns)] }

#guard isWebhookConfiguration certManager && !isWebhookConfiguration selector
#guard (webhooksOf certManager).map (·.service) == [some ("cert-manager", "cert-manager-webhook")]
#guard (webhooksOf certManager).any (·.intercepts certificate)
#guard !(webhooksOf certManager).any (·.intercepts { certificate with namespaceLabels := [("cert-manager.io/disable-validation", "true")] })
#guard !(webhooksOf certManager).any (·.intercepts (deployment "web"))
#guard (webhooksOf kyverno).any (·.intercepts (deployment "web"))
#guard !(webhooksOf kyverno).any (·.intercepts (deployment "kyverno"))
#guard !(webhooksOf kyverno).any (·.intercepts { certificate with group := "example.com" })
#guard !(webhooksOf kyverno).any (·.intercepts { deployment "web" with namespaced := false })

#guard ["ConfigMap", "Widget", "Namespace", "ValidatingWebhookConfiguration", "Pod", "ServiceAccount"].mergeSort
  (installPhase · ≤ installPhase ·) == ["Namespace", "ServiceAccount", "ConfigMap", "Pod", "Widget", "ValidatingWebhookConfiguration"]

def clusters := parse r#"{"kind": "CustomResourceDefinition", "metadata": {"name": "clusters.cluster.x-k8s.io"},
  "spec": {"versions": [{"name": "v1beta1"}, {"name": "v1alpha4"}],
    "conversion": {"strategy": "Webhook", "webhook": {"conversionReviewVersions": ["v1"],
    "clientConfig": {"service": {"namespace": "capi-system", "name": "capi-webhook-service"}}}}}}"#

#guard conversionService clusters == some ("capi-system", "capi-webhook-service")
#guard conversionService (parse r#"{"spec": {"conversion": {"strategy": "None"}}}"#) == none
#guard conversionService (clusters.setObjVal! "spec" ((clusters.getObjValD "spec").setObjVal! "versions" (Json.arr #[Json.mkObj [("name", "v1beta1")]]))) == none
#guard conversionService (parse r#"{"spec": {}}"#) == none
#guard builtinGroup "" && builtinGroup "apps" && builtinGroup "networking.k8s.io"
#guard !builtinGroup "cluster.x-k8s.io" && !builtinGroup "cert-manager.io"

end Tests.Admission
