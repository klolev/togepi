module

public import Togepi.K8s.Core.V1.ServiceAccount

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure PolicyRule where
  apiGroups : List String := [""]
  resources : List String
  verbs : List String
  deriving ToJson

structure ClusterRole (_ : Unit) where
  rules : List PolicyRule
  deriving ToJson

instance : Kind ClusterRole := ⟨⟨"rbac.authorization.k8s.io", "v1", "ClusterRole"⟩⟩

structure Role (ns : Namespace) where
  rules : List PolicyRule
  deriving ToJson

instance : Kind Role := ⟨⟨"rbac.authorization.k8s.io", "v1", "Role"⟩⟩

inductive RoleRef (ns : Namespace)
  | cluster (role : Reference ClusterRole ())
  | role (role : Reference Role ns)

instance : Coe (Reference ClusterRole ()) (RoleRef ns) := ⟨.cluster⟩
instance : Coe (Reference Role ns) (RoleRef ns) := ⟨.role⟩

def roleRefJson (kind name : String) : Json :=
  Json.mkObj [("apiGroup", "rbac.authorization.k8s.io"), ("kind", toJson kind), ("name", toJson name)]

instance : ToJson (RoleRef ns) where
  toJson
    | .cluster role => roleRefJson "ClusterRole" role.name
    | .role role => roleRefJson "Role" role.name

abbrev Subject := (subjectNamespace : Namespace) × Reference ServiceAccount subjectNamespace

def renderSubjects (subjects : List Subject) : Json :=
  toJson <| subjects.map fun ⟨subjectNamespace, account⟩ => Json.mkObj
    [("kind", "ServiceAccount"), ("name", toJson account.name), ("namespace", toJson subjectNamespace)]

structure RoleBinding (ns : Namespace) where
  role : RoleRef ns
  subjects : List Subject

instance : Kind RoleBinding := ⟨⟨"rbac.authorization.k8s.io", "v1", "RoleBinding"⟩⟩

instance : ToJson (RoleBinding ns) where
  toJson b := Json.mkObj [("roleRef", toJson b.role), ("subjects", renderSubjects b.subjects)]

structure ClusterRoleBinding (_ : Unit) where
  role : Reference ClusterRole ()
  subjects : List Subject

instance : Kind ClusterRoleBinding := ⟨⟨"rbac.authorization.k8s.io", "v1", "ClusterRoleBinding"⟩⟩

instance : ToJson (ClusterRoleBinding u) where
  toJson b := Json.mkObj [("roleRef", roleRefJson "ClusterRole" b.role.name), ("subjects", renderSubjects b.subjects)]

end Togepi
