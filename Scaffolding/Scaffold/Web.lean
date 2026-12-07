import Togepi
open Togepi

namespace Scaffold.Web

structure Labels where
  app : String
  deriving Keys

structure Config where
  logLevel : String

keysOf Config where
  logLevel := "LOG_LEVEL"

def config (ns : Namespace) : Object (ConfigMap Config) ns :=
  { metadata := { name := "web-config" }, body := { data := { logLevel := "info" } } }

def deployment (ns : Namespace) :=
  Object.of (Deployment Labels _) ns
  { metadata := { name := "web" }
    body :=
      { replicas := 2
        labels := { app := "web" }
        spec := { containers := { "web" := {
          image := "nginx:1.27"
          ports := { "http" := 80 }
          env := { "LOG_LEVEL" := .fromKey ((config ns).ref.key .logLevel) } } } } } }

def service (ns : Namespace) : Object Service ns :=
  { metadata := { name := "web" }, body := { selector := (deployment ns).selector, ports := [{ target := "http" }] } }

def app (ns : Namespace) : Bundle := { objects := [config ns, deployment ns, service ns] }

end Scaffold.Web
