module

public import Togepi.Helm.Package
public import Togepi.Schema
public import Togepi.Rendered
public import Togepi.Cluster
public import Togepi.Builder

@[expose] public section

open Lean (Json)

namespace Togepi.Helm

structure Packaged where
  package : Except String Package
  schemas : Schemas
  lookup : Bool

def clusterScopedKinds : List String :=
  [ "Namespace", "Node", "PersistentVolume", "ClusterRole", "ClusterRoleBinding", "CustomResourceDefinition"
  , "StorageClass", "CSIDriver", "CSINode", "VolumeAttachment", "VolumeAttributesClass", "PriorityClass", "RuntimeClass", "IngressClass"
  , "MutatingWebhookConfiguration", "ValidatingWebhookConfiguration", "MutatingAdmissionPolicy", "MutatingAdmissionPolicyBinding"
  , "ValidatingAdmissionPolicy", "ValidatingAdmissionPolicyBinding", "APIService", "CertificateSigningRequest", "ClusterTrustBundle"
  , "FlowSchema", "PriorityLevelConfiguration", "DeviceClass", "ResourceSlice", "ServiceCIDR", "IPAddress" ]

def placed (schemas : Schemas) (ns : Namespace) (object : Json) : Json :=
  let kind := (object.getObjValAs? String "kind").toOption.getD ""
  let clusterScoped := match (Codegen.gvk object).bind (List.lookup · schemas.scopes) with
    | some scope => scope == "Cluster"
    | none => clusterScopedKinds.contains kind
  let metadata := (object.getObjVal? "metadata").toOption.getD (Json.mkObj [])
  if clusterScoped || (metadata.getObjVal? "namespace").isOk then object
  else object.setObjVal! "metadata" (metadata.setObjVal! "namespace" ns)

partial def generated : Json → Bool
  | .str text => text.contains generatedValue
  | .arr items => items.any generated
  | .obj fields => fields.any fun _ value => generated value
  | _ => false

def refused (name message : String) : AnyObject :=
  { id := ⟨⟨"", "v1", "Chart"⟩, name, none⟩, json := .null, problems := [message], rendered := true }

def Packaged.objects (chart : Packaged) (values : Json) (name : String) (capabilities : Capabilities) (ns : Namespace) : List AnyObject :=
  let rendered (answers : Option (Array Json)) : Except Stop (List Json) := do
    render (← chart.package) values name ns capabilities answers
  match rendered none with
  | .error stop => [refused name (toString stop)]
  | .ok objects =>
  let objects := objects.map (placed chart.schemas ns)
  let identified := objects.filterMap fun json => (ObjectId.ofJson? json).map (·, json)
  objects.map fun json =>
    match ObjectId.ofJson? json with
    | none => refused name s!"{name} renders an object without a name: {(json.compress.take 100)}"
    | some id =>
      { id, json, rendered := true
        chart := if !generated json then none else some
          { name := (chart.package.map (·.name)).toOption.getD "", release := name, values, releaseNamespace := ns, lookup := chart.lookup
            render := rendered ∘ some }
        podSecurity := ((Rendered.pod? json).map (·.security.violations)).getD [], enforces := Rendered.namespaceLevel? json
        exclusive := Rendered.exclusiveClaim json, mounts := Rendered.mountedClaims (id.ns.getD ns) json
        problems := if id.isCustomResourceDefinition then [] else
          (((chart.schemas.check json).getD []) ++ Rendered.problems json ++ Rendered.unexposedPorts identified (id, json)).map (s!"{id}: {·}") }

partial def overlaid (values raw : Json) : Json :=
  match values, raw with
  | .obj fields, .obj others => .obj (others.foldl (init := fields) fun fields key value =>
      fields.insert key (((fields.get? key).map (overlaid · value)).getD value))
  | _, _ => raw

def Packaged.release (chart : Packaged) (values : Json) (name : String) (capabilities : Capabilities) (raw : Json := .null) : Namespaced Unit :=
  fun ns => Builder.emit (chart.objects (if raw == .null then values else overlaid values raw) name capabilities ns)

end Togepi.Helm
