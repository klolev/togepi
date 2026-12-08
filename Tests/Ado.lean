import Tests.Read
open Lean Togepi

namespace Tests.Ado

open Tests Tests.Read

def operator : Builder Unit := ado
  role
  namespaced "operators" (app "operator")

def tenants : List String := ["a", "b"]

def production : Bool := true

def layout : Manifest := .of ado
  operator
  awaitReady operator
  for tenant in tenants do
    namespaced tenant ado
      config "web"
      awaitReady (config "web")
      app "api"
  if production then
    namespaced "prod" (app "web")
  else
    namespaced "dev" (app "web")
  unless production do
    namespaced "scratch" (app "tmp")
  match production with
  | true => awaitReady
  | false => pure ()
  namespaced "late" (app "late")

def dependencies (name : String) : List String :=
  ((layout.bundle.objects.find? (toString ·.id == name)).map (·.dependsOn.map toString)).getD []

#guard layout.bundle.objects.map (toString ·.id) ==
  [ "ClusterRole reader", "Namespace operators", "ConfigMap operators/operator-config", "Pod operators/operator"
  , "Namespace a", "ConfigMap a/web-config", "ConfigMap a/api-config", "Pod a/api"
  , "Namespace b", "ConfigMap b/web-config", "ConfigMap b/api-config", "Pod b/api"
  , "Namespace prod", "ConfigMap prod/web-config", "Pod prod/web"
  , "Namespace late", "ConfigMap late/late-config", "Pod late/late" ]
#guard dependencies "Pod a/api" ==
  ["ClusterRole reader", "Namespace operators", "ConfigMap operators/operator-config", "Pod operators/operator", "ConfigMap a/web-config"]
#guard dependencies "Namespace b" ==
  ["ClusterRole reader", "Namespace operators", "ConfigMap operators/operator-config", "Pod operators/operator"]
#guard layout.bundle.objects.filterMap (fun o => if o.stage == 1 then some (toString o.id) else none) ==
  ["Namespace late", "ConfigMap late/late-config", "Pod late/late"]

/-- error: `node` is read but never used -/
#guard_msgs in
example : Fleet Unit := ado
  let node ← mgmt.read rookNode
  kubeconfig mgmt (namespaced "tenants" (config "capi"))

/-- error: `return` must be the last line of an ado block -/
#guard_msgs in
example : Read String := ado
  let node ← mgmt.read rookNode
  return node.userID
  role

/-- error: failed to synthesize instance of type class
  Bind Builder

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : Builder Unit := do
  role
  namespaced "operators" (app "operator")

end Tests.Ado
