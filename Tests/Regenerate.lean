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
  let retained := Codegen.retainedModule "Tests.Generated.WidgetRetained" ["Tests.Generated.WidgetHistory"]
    [(⟨"example.com", "v1", "Widget"⟩, "1.0.0", "Tests.Generated.«1.0.0».V1.Widget"),
     (⟨"example.com", "v2beta1", "Widget"⟩, "1.0.0", "Tests.Generated.«1.0.0».V2beta1.Widget")]
  let text ← IO.FS.readFile "Tests/Fixtures/bundle.yaml"
  let bundle ← IO.ofExcept (Codegen.bundleModule "Tests.Generated.Widgets" text (← IO.ofExcept (Yaml.parse text)) true)
  return [("Tests/Generated/Widget.lean", widget.source), ("Tests/Generated/WidgetHistory.lean", history.source),
    ("Tests/Generated/WidgetRetained.lean", retained),
    ("Tests/Generated/Widgets.lean", bundle)]

def main : IO Unit := do
  for (path, source) in ← generated do IO.FS.writeFile path source
