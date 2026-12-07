import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Workloads

def db (ns : Namespace) :=
  Object.of (StatefulSet AppLabels _) ns
  { metadata := { name := "db" }
    body :=
      { replicas := 3
        serviceName := "db"
        labels := { app := "db", tier := "data" }
        selector := some [.app]
        spec := { containers := { "postgres" := { image := "postgres", ports := { "postgres" := 5432 } } } } } }

def dbService (ns : Namespace) : Object Service ns :=
  { metadata := { name := "db" }, body := { selector := (db ns).selector, ports := [{ target := "postgres" }] } }

def agent (ns : Namespace) :=
  Object.of (DaemonSet AppLabels _) ns
  { metadata := { name := "agent" }
    body :=
      { labels := { app := "agent", tier := "infra" }
        spec := { containers := { "agent" := { image := "agent", ports := { "metrics" := 9100 } } } } } }

def agentService (ns : Namespace) : Object Service ns :=
  { metadata := { name := "agent" }, body := { selector := (agent ns).selector, ports := [{ target := "metrics" }] } }

#guard (toJson (db "prod")).compress ==
  "{\"apiVersion\":\"apps/v1\",\"kind\":\"StatefulSet\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"db\",\"namespace\":\"prod\"},\"spec\":{\"replicas\":3,\"selector\":{\"matchLabels\":{\"app.kubernetes.io/name\":\"db\"}},\"serviceName\":\"db\",\"template\":{\"metadata\":{\"labels\":{\"app.kubernetes.io/name\":\"db\",\"tier\":\"data\"}},\"spec\":{\"containers\":[{\"image\":\"postgres\",\"name\":\"postgres\",\"ports\":[{\"containerPort\":5432,\"name\":\"postgres\"}]}]}}}}"
#guard (toJson (dbService "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Service\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"db\",\"namespace\":\"prod\"},\"spec\":{\"ports\":[{\"name\":\"postgres\",\"port\":5432,\"targetPort\":\"postgres\"}],\"selector\":{\"app.kubernetes.io/name\":\"db\"}}}"
#guard (toJson (agent "prod")).compress ==
  "{\"apiVersion\":\"apps/v1\",\"kind\":\"DaemonSet\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"agent\",\"namespace\":\"prod\"},\"spec\":{\"selector\":{\"matchLabels\":{\"app.kubernetes.io/name\":\"agent\",\"tier\":\"infra\"}},\"template\":{\"metadata\":{\"labels\":{\"app.kubernetes.io/name\":\"agent\",\"tier\":\"infra\"}},\"spec\":{\"containers\":[{\"image\":\"agent\",\"name\":\"agent\",\"ports\":[{\"containerPort\":9100,\"name\":\"metrics\"}]}]}}}}"
#guard (toJson (agentService "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Service\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"agent\",\"namespace\":\"prod\"},\"spec\":{\"ports\":[{\"name\":\"metrics\",\"port\":9100,\"targetPort\":\"metrics\"}],\"selector\":{\"app.kubernetes.io/name\":\"agent\",\"tier\":\"infra\"}}}"

/--
error: could not synthesize default value for field 'exposed' of 'Togepi.ServicePort' using tactics
---
error: port metrics is not exposed; exposed ports: postgres
-/
#guard_msgs in
example (ns : Namespace) : Object Service ns :=
  { metadata := { name := "db" }, body := { selector := (db ns).selector, ports := [{ target := "metrics" }] } }

end Tests.Workloads
