import Togepi
open Lean (Json ToJson toJson JsonNumber)
open Togepi

namespace Tests.Generated.V1

structure WidgetSpecParts where
  count : Int

instance : ToJson WidgetSpecParts where
  toJson value := compactObject [("count", toJson value.count)]

/-- How big the widget is. -/
inductive WidgetSpecSize where
  | Small
  | Large

instance : ToJson WidgetSpecSize where
  toJson
    | .Small => Json.str "Small"
    | .Large => Json.str "Large"

structure WidgetSpec where
  choice : Option Json := none
  enabled : Option Bool := none
  labels : KeyMap String := {}
  matrix : List (List Int) := []
  parts : KeyMap WidgetSpecParts := {}
  port : Option IntOrString := none
  ratio : Option JsonNumber := none
  replicas : Option Int := none
  settings : Option Json := none
  /-- How big the widget is. -/
  size : WidgetSpecSize
  type : Option String := none

instance : ToJson WidgetSpec where
  toJson value := compactObject [("choice", toJson value.choice), ("enabled", toJson value.enabled), ("labels", value.labels.toJsonWith toJson), ("matrix", toJson value.matrix), ("parts", value.parts.toNamedList "name"), ("port", toJson value.port), ("ratio", toJson value.ratio), ("replicas", toJson value.replicas), ("settings", toJson value.settings), ("size", toJson value.size), ("type", toJson value.type)]

/-- A widget. Comments like - / must not break docs. -/
structure Widget (scope : Namespace) where
  spec : WidgetSpec

instance : ToJson (Widget scope) where
  toJson value := compactObject [("spec", toJson value.spec)]

instance : Kind Widget := ⟨⟨"example.com", "v1", "Widget"⟩⟩

instance (priority := low) : Readiness Widget := ⟨some (.condition "Ready")⟩

end Tests.Generated.V1

namespace Tests.Generated.V2beta1

structure WidgetSpec where
  size : Option String := none

instance : ToJson WidgetSpec where
  toJson value := compactObject [("size", toJson value.size)]

structure Widget (scope : Namespace) where
  spec : Option WidgetSpec := none

instance : ToJson (Widget scope) where
  toJson value := compactObject [("spec", toJson value.spec)]

instance : Kind Widget := ⟨⟨"example.com", "v2beta1", "Widget"⟩⟩

end Tests.Generated.V2beta1
