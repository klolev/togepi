import Tests.Fixtures
open Togepi Tests

namespace Tests.Keys

#guard Keys.name (K := AppConfig) AppConfig.Key.logLevel == "LOG_LEVEL"
#guard Keys.name (K := AppConfig) AppConfig.Key.port == "port"
#guard Keys.name (K := Credentials) Credentials.Key.password == "password"

example (ns : Namespace) : KeyRef (ConfigMap AppConfig) ns := (config "web" ns).ref.key .logLevel

example (ns : Namespace) (raw : Object (ConfigMap StringMap) ns) : KeyRef (ConfigMap StringMap) ns :=
  raw.ref.key "anything"

/--
error: Unknown constant `Togepi.Keys.Key.password`

Note: Inferred this name from the expected resulting type of `.password`:
  Keys.Key (HasKeys.Data (ConfigMap AppConfig))
---
error: Unknown constant `Tests.AppConfig.Key.password`

Note: Inferred this name from the expected resulting type of `.password`:
  Keys.Key (HasKeys.Data (ConfigMap AppConfig))
-/
#guard_msgs in
example (ns : Namespace) : KeyRef (ConfigMap AppConfig) ns := (config "web" ns).ref.key .password

/-- error: Fields missing: `port` -/
#guard_msgs (substring := true) in
example : Object (ConfigMap AppConfig) "prod" :=
  { metadata := { name := "app" }, body := { data := { logLevel := "debug" } } }

structure Unknown where
  a : String

/--
error: Tests.Keys.Unknown has no field b
-/
#guard_msgs in
keysOf Unknown where
  b := "x"

structure Clash where
  a : String
  b : String

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: a
-/
#guard_msgs in
keysOf Clash where
  b := "a"

#guard (Lean.toJson ({ logLevel := "debug", port := "80" } : AppConfig)).compress == "{\"LOG_LEVEL\":\"debug\",\"port\":\"80\"}"

structure Both where
  a : String
  deriving Lean.ToJson

keysOf Both where
  a := "A"

#guard (Lean.toJson ({ a := "x" } : Both)).compress == "{\"A\":\"x\"}"

structure DerivedBoth where
  a : String
  deriving Keys, Lean.ToJson

#guard (Lean.toJson ({ a := "x" } : DerivedBoth)).compress == "{\"a\":\"x\"}"

/--
error: field b of Tests.Keys.MixedKeys can't be stored as text: List Nat has no Field instance
-/
#guard_msgs in
structure MixedKeys where
  a : String
  b : List Nat
  deriving Keys

structure Settings where
  mode : String
  debug : Option String
  deriving Keys

#guard (Lean.toJson ({ mode := "a", debug := none } : Settings)).compress == "{\"mode\":\"a\"}"
#guard (Lean.toJson ({ mode := "a", debug := some "1" } : Settings)).compress == "{\"debug\":\"1\",\"mode\":\"a\"}"

def settings : Object (ConfigMap Settings) "prod" :=
  { metadata := { name := "settings" }, body := { data := { mode := "a", debug := none } } }

#guard (Lean.toJson (EnvVar.fromKey (settings.ref.key .debug) : EnvVar "prod")).compress ==
  "{\"valueFrom\":{\"configMapKeyRef\":{\"key\":\"debug\",\"name\":\"settings\",\"optional\":true}}}"
#guard (Lean.toJson (EnvVar.fromKey (settings.ref.key .mode) : EnvVar "prod")).compress ==
  "{\"valueFrom\":{\"configMapKeyRef\":{\"key\":\"mode\",\"name\":\"settings\"}}}"

end Tests.Keys
