import Togepi
import Tests.Generated.Widget
open Lean (Json ToJson toJson FromJson fromJson? JsonNumber)
open Togepi

namespace Tests.Generated.«1.0.0».V1

structure WidgetSpec where
  address : Option String := none
  choice : Option Json := none
  enabled : Option Bool := none
  labels : KeyMap String := {}
  legacy : Option String := none
  matrix : List (List Int) := []
  parts : KeyMap Tests.Generated.V1.WidgetSpecParts := {}
  port : Option IntOrString := none
  ratio : Option JsonNumber := none
  replicas : Option Int := none
  settings : Option Json := none
  /-- How big the widget is. -/
  size : Tests.Generated.V1.WidgetSpecSize
  type : Option String := none

instance : ToJson WidgetSpec where
  toJson value := compactObject [("address", toJson value.address), ("choice", toJson value.choice), ("enabled", toJson value.enabled), ("labels", value.labels.toJsonWith toJson), ("legacy", toJson value.legacy), ("matrix", toJson value.matrix), ("parts", value.parts.toNamedList "name"), ("port", toJson value.port), ("ratio", toJson value.ratio), ("replicas", toJson value.replicas), ("settings", toJson value.settings), ("size", toJson value.size), ("type", toJson value.type)]

instance : FromJson WidgetSpec where
  fromJson? json := return { address := ← Decode.optional json "address", choice := ← Decode.optional json "choice", enabled := ← Decode.optional json "enabled", labels := ← Decode.withDefault json "labels" {}, legacy := ← Decode.optional json "legacy", matrix := ← Decode.withDefault json "matrix" [], parts := ← Decode.named "name" json "parts", port := ← Decode.optional json "port", ratio := ← Decode.optional json "ratio", replicas := ← Decode.optional json "replicas", settings := ← Decode.optional json "settings", size := ← Decode.required json "size", type := ← Decode.optional json "type" }

/-- A widget. Comments like - / must not break docs. -/
structure Widget (scope : Namespace) where
  spec : WidgetSpec

instance : ToJson (Widget scope) where
  toJson value := compactObject [("spec", toJson value.spec)]

instance : FromJson (Widget scope) where
  fromJson? json := return { spec := ← Decode.required json "spec" }

instance : Kind Widget := ⟨⟨"example.com", "v1", "Widget"⟩⟩

end Tests.Generated.«1.0.0».V1

namespace Tests.Generated.«1.0.0».V2beta1

abbrev Widget := Tests.Generated.V2beta1.Widget

end Tests.Generated.«1.0.0».V2beta1
