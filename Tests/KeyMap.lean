import Togepi
open Togepi

namespace Tests.KeyMap

example (v : String) : StringMap := KeyMap.ofList [("a", v), ("b", "x")]

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: a, c
-/
#guard_msgs in
example (v : String) : StringMap := KeyMap.ofList [("a", v), ("b", "x"), ("a", "y"), ("c", v), ("c", "z")]

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: can't prove these keys are distinct at compile time: app and "sidecar"
use literal keys, or pass a proof with (unique := ...)
-/
#guard_msgs in
example (app : String) : KeyMap Nat := { (app) := 1, "sidecar" := 2 }

example (app : String) : KeyMap Nat := { (app) := 1 }

def base (v : String) : StringMap := { "a" := v, "b" := "x" }

example (v : String) : StringMap := (base v).append { "c" := v }

/--
error: could not synthesize default value for parameter 'unique' using tactics
---
error: duplicate keys: b
-/
#guard_msgs in
example (v : String) : StringMap := (base v).append { "b" := v }

#guard (KeyMap.ofList [("b", 1), ("a", 2)]).keys == ["b", "a"]

#guard ({ "b" := 1, "a" := 2, } : KeyMap Nat).keys == ["b", "a"]

structure Point where
  x : Nat
#guard ({ x := 1 } : Point).x == 1

end Tests.KeyMap
