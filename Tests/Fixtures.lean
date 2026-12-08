import Togepi
open Lean Togepi

namespace Tests

structure AppConfig where
  logLevel : String
  port : String

keysOf AppConfig where
  logLevel := "LOG_LEVEL"

structure AppLabels where
  app : String
  tier : String

keysOf AppLabels where
  app := "app.kubernetes.io/name"

structure Credentials where
  password : String
  deriving Keys

def config (app : String) (ns : Namespace) : Object (ConfigMap AppConfig) ns :=
  { metadata := { name := s!"{app}-config" }, body := { data := { logLevel := "debug", port := "8080" } } }

def pod (app : String) (cfg : Object (ConfigMap AppConfig) ns) : Object (Pod []) ns :=
  { metadata := { name := app }
    body := { spec := { containers := { (app) := { image := "nginx", env := { "LOG_LEVEL" := .fromKey (cfg.ref.key .logLevel) } } } } } }

def app (name : String) (ns : Namespace) : Bundle :=
  let cfg := config name ns
  { objects := [cfg, pod name cfg] }

def role : Object ClusterRole () :=
  { metadata := { name := "reader" }, body := { rules := [{ resources := ["pods"], verbs := ["get"] }] } }

def namespaces : Bundle := ⟨[Namespace.object "prod"]⟩

end Tests
