import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Rbac

def account (ns : Namespace) : Object ServiceAccount ns := { metadata := { name := "app" }, body := {} }

def reader (ns : Namespace) : Object Role ns :=
  { metadata := { name := "reader" }, body := { rules := [{ resources := ["configmaps"], verbs := ["get", "list"] }] } }

def binding (ns : Namespace) : Object RoleBinding ns :=
  { metadata := { name := "reader" }, body := { role := (reader ns).ref, subjects := [⟨ns, (account ns).ref⟩] } }

def clusterBinding : Object ClusterRoleBinding () :=
  { metadata := { name := "reader" }, body := { role := role.ref, subjects := [⟨"ops", (account "ops").ref⟩] } }

#guard (toJson (reader "prod")).compress ==
  "{\"apiVersion\":\"rbac.authorization.k8s.io/v1\",\"kind\":\"Role\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"reader\",\"namespace\":\"prod\"},\"rules\":[{\"apiGroups\":[\"\"],\"resources\":[\"configmaps\"],\"verbs\":[\"get\",\"list\"]}]}"
#guard (toJson (binding "prod")).compress ==
  "{\"apiVersion\":\"rbac.authorization.k8s.io/v1\",\"kind\":\"RoleBinding\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"reader\",\"namespace\":\"prod\"},\"roleRef\":{\"apiGroup\":\"rbac.authorization.k8s.io\",\"kind\":\"Role\",\"name\":\"reader\"},\"subjects\":[{\"kind\":\"ServiceAccount\",\"name\":\"app\",\"namespace\":\"prod\"}]}"
#guard (toJson clusterBinding).compress ==
  "{\"apiVersion\":\"rbac.authorization.k8s.io/v1\",\"kind\":\"ClusterRoleBinding\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"reader\"},\"roleRef\":{\"apiGroup\":\"rbac.authorization.k8s.io\",\"kind\":\"ClusterRole\",\"name\":\"reader\"},\"subjects\":[{\"kind\":\"ServiceAccount\",\"name\":\"app\",\"namespace\":\"ops\"}]}"

/--
error: Type mismatch
  (reader "default").ref
has type
  Reference Role "default"
but is expected to have type
  RoleRef ns
-/
#guard_msgs in
example (ns : Namespace) : Object RoleBinding ns :=
  { metadata := { name := "reader" }, body := { role := (reader "default").ref, subjects := [] } }

end Tests.Rbac
