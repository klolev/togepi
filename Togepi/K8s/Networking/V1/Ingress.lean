module

public import Togepi.K8s.Core.V1.Service
public import Togepi.K8s.Core.V1.Secret

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure TlsKeys where
  crt : String
  key : String

keysOf TlsKeys where
  crt := "tls.crt"
  key := "tls.key"

structure IngressBackend (ns : Namespace) where
  private mk ::
  service : String
  port : String

set_option linter.unusedVariables false in
@[no_expose] def IngressBackend.of (service : Object Service ns) (port : String)
    (exposed : port ∈ service.body.portNames := by port_exposed) : IngressBackend ns :=
  ⟨service.metadata.name, port⟩

instance : ToJson (IngressBackend ns) where
  toJson b := Json.mkObj [("service", Json.mkObj [("name", toJson b.service), ("port", Json.mkObj [("name", toJson b.port)])])]

structure IngressPath (ns : Namespace) where
  path : String := "/"
  pathType : String := "Prefix"
  backend : IngressBackend ns
  deriving ToJson

structure IngressRule (ns : Namespace) where
  host : Option String := none
  paths : List (IngressPath ns)

instance : ToJson (IngressRule ns) where
  toJson r := compactObject [("host", toJson r.host), ("http", Json.mkObj [("paths", toJson r.paths)])]

structure IngressTls (ns : Namespace) where
  hosts : List String
  secret : Reference (Secret TlsKeys) ns

instance : ToJson (IngressTls ns) where
  toJson t := Json.mkObj [("hosts", toJson t.hosts), ("secretName", toJson t.secret.name)]

structure Ingress (ns : Namespace) where
  ingressClassName : Option String := none
  rules : List (IngressRule ns)
  tls : List (IngressTls ns) := []

instance : Kind Ingress := ⟨⟨"networking.k8s.io", "v1", "Ingress"⟩⟩

instance : ToJson (Ingress ns) where
  toJson i := Json.mkObj [("spec", compactObject
    [("ingressClassName", toJson i.ingressClassName), ("rules", toJson i.rules), ("tls", toJson i.tls)])]

end Togepi
