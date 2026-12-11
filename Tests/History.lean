import Togepi.History
import Tests.Generated.WidgetHistory
open Lean Togepi

namespace Tests.History

def parse (text : String) : Json := (Json.parse text).toOption.getD .null

def roundTrip (old new : String) : Bool :=
  (History.patch (parse old) (History.diff (parse old) (parse new))).toOption == some (parse new)

#guard roundTrip r#"{"a": 1, "b": {"c": [1, 2], "d": "x"}}"# r#"{"a": 2, "b": {"c": [1, 3], "e": true}}"#
#guard roundTrip r#"{"a/b": {"~c": 1}, "list": [1]}"# r#"{"a/b": {"~c": 2}, "list": [1, 2, 3]}"#
#guard roundTrip r#"{"versions": [{"name": "v1", "schema": {"type": "object"}}]}"# r#"{"versions": [{"name": "v1", "schema": {"type": "string"}}]}"#
#guard (History.diff (parse r#"{"a": [1, 2], "b": 1}"#) (parse r#"{"a": [1, 2], "b": 1}"#)).isEmpty
#guard History.diff (parse r#"{"a": {"b": 1, "c": 2}}"#) (parse r#"{"a": {"b": 1, "c": 3}}"#) ==
  [parse r#"{"op": "replace", "path": "/a/c", "value": 3}"#]

def definitions (size : Nat) : History.Definitions := [("widgets", parse s!"\{\"size\": {size}}")]

def retained : Except String (List (String × History.Definitions)) := do
  let first ← History.advance "1.20.11" (definitions 20) [] "1.21.3" (definitions 213)
  let second ← History.advance "1.21.3" (definitions 213) first "1.21.4" (definitions 214)
  History.versions (definitions 214) second

#guard (retained.toOption.map (·.map fun (version, definitions) => (version, (definitions.map (·.2.compress))))) ==
  some [("1.21.3", ["{\"size\":213}"]), ("1.20.11", ["{\"size\":20}"])]

def downgraded : Except String (List (String × History.Definitions)) := do
  let first ← History.advance "1.20.11" (definitions 20) [] "1.21.3" (definitions 213)
  let second ← History.advance "1.21.3" (definitions 213) first "1.20.11" (definitions 20)
  History.versions (definitions 20) second

#guard (downgraded.toOption.map (·.map (·.1))) == some ["1.21.3"]

def pruned : Except String (List (String × History.Definitions)) := do
  let first ← History.advance "1.19.0" (definitions 19) [] "1.20.11" (definitions 20)
  let second ← History.advance "1.20.11" (definitions 20) first "1.21.4" (definitions 214)
  History.versions (definitions 214) (← History.keep (definitions 214) second ["1.19.0"])

#guard (pruned.toOption.map (·.map fun (version, definitions) => (version, (definitions.map (·.2.compress))))) ==
  some [("1.19.0", ["{\"size\":19}"])]

def migrate (old : Generated.«1.0.0».V1.Widget ns) : Generated.V1.Widget ns :=
  { spec := { old.spec with timeout := old.spec.legacy } }

def deployed : Json := parse r#"{"apiVersion": "example.com/v1", "kind": "Widget", "metadata": {"name": "gear"},
  "spec": {"size": "Large", "legacy": "30s", "parts": [{"name": "tooth", "count": 12}]}}"#

#guard ((fromJson? deployed : Except String (Generated.«1.0.0».V1.Widget "prod")).toOption.map
    fun old => (toJson (migrate old)).compress) ==
  some r#"{"spec":{"parts":[{"count":12,"name":"tooth"}],"size":"Large","timeout":"30s"}}"#

example : Generated.«2.0.0».V1.Widget = Generated.V1.Widget := rfl
example : Generated.«1.0.0».V2beta1.Widget = Generated.V2beta1.Widget := rfl

end Tests.History
