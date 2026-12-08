import Tests.Regenerate
import Tests.Generated.Widget
import Tests.Generated.Widgets
open Lean Togepi

namespace Tests.Codegen

/-- info: generated modules are up to date -/
#guard_msgs in
#eval do
  for (path, source) in ← generated do
    unless (← IO.FS.readFile path) == source do
      IO.println s!"{path} is out of date: lake env lean --run Tests/Regenerate.lean"
      return
  IO.println "generated modules are up to date"

def widget : Object Generated.V1.Widget "prod" :=
  { metadata := { name := "gear" }
    body := { spec := {
      size := .Large
      port := 8080
      type := "spur"
      labels := { "color" := "red" }
      parts := { "tooth" := { count := 12 } }
      matrix := [[1, 2], [3]] } } }

#guard (toJson widget).compress ==
  "{\"apiVersion\":\"example.com/v1\",\"kind\":\"Widget\",\"metadata\":{\"name\":\"gear\",\"namespace\":\"prod\"},\"spec\":{\"labels\":{\"color\":\"red\"},\"matrix\":[[1,2],[3]],\"parts\":[{\"count\":12,\"name\":\"tooth\"}],\"port\":8080,\"size\":\"Large\",\"type\":\"spur\"}}"

def widgets : Manifest := { bundle := Generated.Widgets.bundle { VERSION := "1.2.0" } ++ ⟨[Namespace.object "prod", widget]⟩ }

#guard widgets.bundle.objects.map (toString ·.id) ==
  ["Namespace widgets", "Deployment widgets/widget-controller", "Namespace prod", "Widget prod/gear"]
#guard (Generated.Widgets.bundle { NAMESPACE := "gears", VERSION := "2.0.0" }).objects.map (·.json.compress) ==
  ["{\"apiVersion\":\"v1\",\"kind\":\"Namespace\",\"metadata\":{\"name\":\"gears\"}}",
   "{\"apiVersion\":\"apps/v1\",\"kind\":\"Deployment\",\"metadata\":{\"name\":\"widget-controller\",\"namespace\":\"gears\"},\"spec\":{\"replicas\":1,\"template\":{\"spec\":{\"containers\":[{\"image\":\"example.com/widget:2.0.0\",\"name\":\"controller\"}]}}}}"]

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
namespace widgets is declared more than once
duplicate object Deployment widgets/widget-controller
-/
#guard_msgs in
example : Manifest := { bundle := Generated.Widgets.bundle { VERSION := "1" } ++ Generated.Widgets.bundle { VERSION := "2" } }

/-- error: Fields missing: `VERSION` -/
#guard_msgs (substring := true) in
example := Generated.Widgets.bundle { NAMESPACE := "gears" }

#guard (placeholders "a ${X} ${Y:=1} ${Z:-two} ${W=3} ${bad thing} ${").map (fun p => (p.name, p.default)) ==
  [("X", none), ("Y", some "1"), ("Z", some "two"), ("W", some "3")]
#guard substituteVariables "${X}-${Y:=1}-${X}" [("X", "a"), ("Y", "b")] == "a-b-a"
#guard ["cilium-crds", "capi_controlplane.talos", "v2alpha1", "3scale"].map Codegen.pascal ==
  ["CiliumCrds", "CapiControlplaneTalos", "V2alpha1", "X3scale"]
#guard ["spec", "end", "x-kubernetes", "_ok", "9lives"].map Codegen.identifier == ["spec", "«end»", "«x-kubernetes»", "_ok", "«9lives»"]
#guard Codegen.literal "a\"b\\c\nd\x01" == "\"a\\\"b\\\\c\\nd\\x01\""

end Tests.Codegen

namespace Tests.Codegen

#guard (widget : AnyObject).readyCheck? == some (.condition "Ready")

instance : Readiness Generated.V1.Widget := ⟨some (.condition "Available")⟩

#guard (widget : AnyObject).readyCheck? == some (.condition "Available")

end Tests.Codegen
