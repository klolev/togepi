module

public import Lean.Data.Json

@[expose] public section

open Lean (Json)

namespace Togepi

def Json.entries (json : Json) : List (String × Json) :=
  match json with
  | .obj entries => entries.toList
  | _ => []

def Json.strings (json : Json) : List String :=
  match json with
  | .arr values => values.toList.filterMap (·.getStr?.toOption)
  | _ => []

abbrev Labels := List (String × String)

def labelsOf (object : Json) : Labels :=
  (Json.entries ((object.getObjValD "metadata").getObjValD "labels")).filterMap fun (key, value) =>
    value.getStr?.toOption.map (key, ·)

def selectorMatches (selector : Json) (labels : Labels) : Bool :=
  let matchLabels := (Json.entries (selector.getObjValD "matchLabels")).all fun (key, value) =>
    value.getStr?.toOption.any (labels.lookup key == some ·)
  let expressions := match selector.getObjValD "matchExpressions" with
    | .arr expressions => expressions.toList
    | _ => []
  matchLabels && expressions.all fun expression =>
    let key := (expression.getObjValAs? String "key").toOption.getD ""
    let values := Json.strings (expression.getObjValD "values")
    match (expression.getObjValAs? String "operator").toOption, labels.lookup key with
    | some "In", some value => values.contains value
    | some "NotIn", some value => !values.contains value
    | some "NotIn", none => true
    | some "Exists", some _ => true
    | some "DoesNotExist", none => true
    | _, _ => false

structure Webhook where
  configuration : String
  name : String
  service : Option (String × String)
  rules : List Json
  namespaceSelector : Json
  objectSelector : Json
  ignoresFailures : Bool

def isWebhookConfiguration (object : Json) : Bool :=
  ["ValidatingWebhookConfiguration", "MutatingWebhookConfiguration"].contains
    ((object.getObjValAs? String "kind").toOption.getD "")

def webhooksOf (configuration : Json) : List Webhook :=
  let name := ((configuration.getObjValD "metadata").getObjValAs? String "name").toOption.getD ""
  match configuration.getObjValD "webhooks" with
  | .arr webhooks => webhooks.toList.map fun webhook =>
      let service := (webhook.getObjValD "clientConfig").getObjValD "service"
      { configuration := name
        name := (webhook.getObjValAs? String "name").toOption.getD ""
        service := do
          let serviceNamespace ← (service.getObjValAs? String "namespace").toOption
          return (serviceNamespace, ← (service.getObjValAs? String "name").toOption)
        rules := match webhook.getObjValD "rules" with | .arr rules => rules.toList | _ => []
        namespaceSelector := webhook.getObjValD "namespaceSelector"
        objectSelector := webhook.getObjValD "objectSelector"
        ignoresFailures := (webhook.getObjValAs? String "failurePolicy").toOption == some "Ignore" }
  | _ => []

structure Admitted where
  group : String
  resource : String
  namespaced : Bool
  labels : Labels
  namespaceLabels : Labels

def Webhook.intercepts (webhook : Webhook) (object : Admitted) : Bool :=
  let any (values : List String) (value : String) := values.contains value || values.contains "*"
  !webhook.ignoresFailures
    && webhook.rules.any (fun rule =>
      any (Json.strings (rule.getObjValD "apiGroups")) object.group
        && (any (Json.strings (rule.getObjValD "resources")) object.resource
          || (Json.strings (rule.getObjValD "resources")).contains "*/*")
        && ((Json.strings (rule.getObjValD "operations")).any (["CREATE", "UPDATE", "*"].contains ·))
        && match (rule.getObjValAs? String "scope").toOption with
          | some "Namespaced" => object.namespaced
          | some "Cluster" => !object.namespaced
          | _ => true)
    && (!object.namespaced || selectorMatches webhook.namespaceSelector object.namespaceLabels)
    && selectorMatches webhook.objectSelector object.labels

def conversionService (definition : Json) : Option (String × String) := do
  let conversion := (definition.getObjValD "spec").getObjValD "conversion"
  guard ((conversion.getObjValAs? String "strategy").toOption == some "Webhook")
  guard ((((definition.getObjValD "spec").getObjValD "versions").getArr?.toOption.map (·.size)).getD 0 > 1)
  let service := ((conversion.getObjValD "webhook").getObjValD "clientConfig").getObjValD "service"
  let serviceNamespace ← (service.getObjValAs? String "namespace").toOption
  return (serviceNamespace, ← (service.getObjValAs? String "name").toOption)

def builtinGroup (group : String) : Bool := !group.contains '.' || group.endsWith ".k8s.io"

def installOrder : List String :=
  [ "Namespace", "NetworkPolicy", "ResourceQuota", "LimitRange", "PriorityClass", "RuntimeClass"
  , "PodDisruptionBudget", "ServiceAccount", "Secret", "ConfigMap", "StorageClass", "PersistentVolume"
  , "PersistentVolumeClaim", "CustomResourceDefinition", "ClusterRole", "ClusterRoleBinding", "Role", "RoleBinding"
  , "Service", "DaemonSet", "Pod", "ReplicaSet", "Deployment", "HorizontalPodAutoscaler", "StatefulSet", "Job"
  , "CronJob", "IngressClass", "Ingress", "APIService" ]

def installPhase (kind : String) : Nat :=
  if ["ValidatingWebhookConfiguration", "MutatingWebhookConfiguration"].contains kind then installOrder.length + 1
  else installOrder.idxOf kind

end Togepi
