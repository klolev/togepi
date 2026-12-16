import Togepi.Values
import Togepi.Helm
open Lean Togepi

namespace Tests.Helm

def identity (object : Json) : String × String :=
  let text (json : Json) (key : String) := (json.getObjValAs? String key).toOption.getD ""
  (text object "kind", text (object.getObjValD "metadata") "name")

partial def differences (ours theirs : Json) (path : String) : List String :=
  if ours == theirs then [] else
  match ours, theirs with
  | .obj left, .obj right => ((left.toList ++ right.toList).map (·.1)).eraseDups.flatMap fun key =>
      differences ((left.get? key).getD .null) ((right.get? key).getD .null) s!"{path}.{key}"
  | _, _ => [s!"{path}\n  togepi: {ours.compress}\n  helm:   {theirs.compress}"]

#eval show IO Unit from do
  let package ← readChart "Tests/Fixtures/gizmo"
  let package ← IO.ofExcept (Helm.Package.load package.toJson.compress)
  let recorded ← IO.ofExcept (Json.parse (← IO.FS.readFile "Tests/Fixtures/gizmo.json") >>= (·.getArr?))
  for recording in recorded do
    let ours ← IO.ofExcept (Helm.render package (recording.getObjValD "values") "x" "ns")
    let theirs ← IO.ofExcept (recording.getObjValAs? (List Json) "objects")
    let names (objects : List Json) := (objects.map identity).mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
    unless names ours == names theirs do throw <| .userError s!"togepi renders {names ours}, helm {names theirs}"
    let found := ours.flatMap fun object => (theirs.filter (identity · == identity object)).flatMap fun other =>
      differences object other (identity object).2
    unless found.isEmpty do throw <| .userError ("\n".intercalate found)

end Tests.Helm
