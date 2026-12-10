import Togepi.Codegen
import Togepi.Core.YamlParse
open Togepi

def generated : IO (List (System.FilePath × String)) := do
  let some crd := ((Yaml.parse (← IO.FS.readFile "Tests/Fixtures/widget-crd.yaml")).toOption.bind List.head?)
    | throw <| .userError "bad widget fixture"
  let (_, widget, _) ← IO.ofExcept (Codegen.crdModule "Tests.Generated" crd)
  let text ← IO.FS.readFile "Tests/Fixtures/bundle.yaml"
  let bundle ← IO.ofExcept (Codegen.bundleModule "Tests.Generated.Widgets" text (← IO.ofExcept (Yaml.parse text)) true)
  return [("Tests/Generated/Widget.lean", widget), ("Tests/Generated/Widgets.lean", bundle)]

def main : IO Unit := do
  for (path, source) in ← generated do IO.FS.writeFile path source
