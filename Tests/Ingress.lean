import Tests.Workloads
open Lean Togepi Tests Tests.Workloads

namespace Tests.Ingress

def tls (ns : Namespace) : Object (Secret TlsKeys) ns :=
  { metadata := { name := "db-tls" }, body := { data := { crt := "CERT", key := "KEY" }, type := "kubernetes.io/tls" } }

def ingress (ns : Namespace) : Object Ingress ns :=
  { metadata := { name := "db" }
    body :=
      { ingressClassName := some "nginx"
        rules := [{ host := some "db.example.com", paths := [{ backend := .of (dbService ns) "postgres" }] }]
        tls := [{ hosts := ["db.example.com"], secret := (tls ns).ref }] } }

#guard (toJson (ingress "prod")).compress ==
  "{\"apiVersion\":\"networking.k8s.io/v1\",\"kind\":\"Ingress\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"db\",\"namespace\":\"prod\"},\"spec\":{\"ingressClassName\":\"nginx\",\"rules\":[{\"host\":\"db.example.com\",\"http\":{\"paths\":[{\"backend\":{\"service\":{\"name\":\"db\",\"port\":{\"name\":\"postgres\"}}},\"path\":\"/\",\"pathType\":\"Prefix\"}]}}],\"tls\":[{\"hosts\":[\"db.example.com\"],\"secretName\":\"db-tls\"}]}}"
#guard (toJson (tls "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Secret\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"db-tls\",\"namespace\":\"prod\"},\"stringData\":{\"tls.crt\":\"CERT\",\"tls.key\":\"KEY\"},\"type\":\"kubernetes.io/tls\"}"

/--
error: could not synthesize default value for parameter 'exposed' using tactics
---
error: port http is not exposed; exposed ports: postgres
-/
#guard_msgs in
example (ns : Namespace) : IngressBackend ns := .of (dbService ns) "http"

/--
error: Application type mismatch: The argument
  dbService "default"
has type
  Object Service "default"
but is expected to have type
  Object Service ns
in the application
  @IngressBackend.of ns (dbService "default")
---
error: could not synthesize default value for parameter 'exposed' using tactics
-/
#guard_msgs in
example (ns : Namespace) : IngressBackend ns := .of (dbService "default") "postgres"

end Tests.Ingress
