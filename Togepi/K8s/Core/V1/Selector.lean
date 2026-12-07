module

public import Togepi.K8s.Core.V1.Pod

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure Selector (ports : List String) (ns : Namespace) where
  matchLabels : StringMap
  portNumbers : List (String × Nat) := []

def Selector.ofLabels [Keys L] (labels : L) (keys : Option (List (Keys.Key L)) := none)
    (portNumbers : List (String × Nat) := []) : Selector ports ns :=
  let names := keys.map (·.map Keys.name)
  ⟨(Keys.toStringMap labels).filter (fun k _ => names.all (·.contains k)), portNumbers⟩

instance : ToJson (Selector ports ns) := ⟨fun s => Json.mkObj [("matchLabels", toJson s.matchLabels)]⟩

end Togepi
