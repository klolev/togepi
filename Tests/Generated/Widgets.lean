import Togepi
import Togepi.Core.YamlParse
import Tests.Generated.Schemas
open Lean (Json)
open Togepi

namespace Tests.Generated.Widgets

structure Variables where
  NAMESPACE : String := "widgets"
  VERSION : String

def source : String := "[\"apiVersion: v1\\nkind: Namespace\\nmetadata:\\n  name: ${NAMESPACE:=widgets}\",\"---\\napiVersion: apps/v1\\nkind: Deployment\\nmetadata:\\n  name: widget-controller\\n  namespace: ${NAMESPACE:=widgets}\\nspec:\\n  replicas: 1\\n  template:\\n    spec:\\n      containers:\\n        - name: controller\\n          image: example.com/widget:${VERSION}\\n\"]"

def uncheckedBundle (vars : Variables) : Bundle :=
  let documents := Yaml.fill source [("NAMESPACE", vars.NAMESPACE), ("VERSION", vars.VERSION)]
  ⟨[
    { id := ⟨⟨"", "v1", "Namespace"⟩, s!"{vars.NAMESPACE}", none⟩, json := documents.getD 0 .null },
    { id := ⟨⟨"apps", "v1", "Deployment"⟩, "widget-controller", some s!"{vars.NAMESPACE}"⟩, json := documents.getD 1 .null }]⟩

def bundle (vars : Variables) : Bundle := Rendered.bundle Tests.Generated.schemas Tests.Generated.customKinds (uncheckedBundle vars)

end Tests.Generated.Widgets
