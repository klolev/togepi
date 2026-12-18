import Togepi.Codegen
import Togepi.Generate
import Togepi.Core.YamlParse
open Togepi

def fixture (path : System.FilePath) : IO Lean.Json := do
  let some crd := ((Yaml.parse (← IO.FS.readFile path)).toOption.bind List.head?)
    | throw <| .userError s!"bad fixture {path}"
  return crd

def generated : IO (List (System.FilePath × String)) := do
  let crd ← fixture "Tests/Fixtures/widget-crd.yaml"
  let old ← fixture "Tests/Fixtures/widget-crd-old.yaml"
  let widget ← IO.ofExcept (Codegen.crdModule "Tests.Generated" crd (versionName := some "2.0.0"))
  let entries ← IO.ofExcept (History.advance "1.0.0" (definitionsOf [old]) [] "2.0.0" (definitionsOf [crd]))
  let [("1.0.0", [(_, rebuilt)])] ← IO.ofExcept (History.versions (definitionsOf [crd]) entries)
    | throw <| .userError "the history didn't rebuild one version"
  unless rebuilt == old do throw <| .userError "the rebuilt CRD differs from the old fixture"
  let history ← IO.ofExcept (Codegen.crdModule "Tests.Generated.«1.0.0»" rebuilt (shared := some widget.known)
    (imports := ["Tests.Generated.Widget"]))
  let text ← IO.FS.readFile "Tests/Fixtures/bundle.yaml"
  let bundle ← IO.ofExcept (Codegen.bundleModule "Tests.Generated.Widgets" text (← IO.ofExcept (Yaml.parse text)) (some (← IO.ofExcept (Yaml.template text))))
  let definitions := Schemas.definitionsSource [crd]
  let schemas := Codegen.schemasModule (hash definitions) ["Tests.Generated.Widget"] widget.customKinds
  let placed (source : String) := source.replace "Vendor" "Tests.Generated"
  let gadget ← IO.ofExcept (Codegen.valuesModule "Tests.Generated.Gadget" (← readChart "Tests/Fixtures/gadget") (Schemas.load "[]"))
  let document ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "Tests/Fixtures/machine.schema.json"))
  let picked := [("VolumeConfig", "volume.Config"), ("MachineConfig", "machine.Config")].map fun (name, definition) =>
    (name, (document.getObjValD "$defs").getObjValD definition)
  let machine := Codegen.schemaModule "Tests.Generated.Machine" "v1.0.0" document picked
  return [("Tests/Generated/Machine.lean", machine), ("Tests/Generated/Widget.lean", widget.source), ("Tests/Generated/WidgetHistory.lean", history.source),
    ("Tests/Generated/Widgets.lean", placed bundle),
    ("Tests/Generated/Schemas.json", definitions), ("Tests/Generated/Schemas.lean", placed schemas), ("Tests/Generated/Gadget.lean", gadget.source)]

def main : IO Unit := do
  for (path, source) in ← generated do IO.FS.writeFile path source
