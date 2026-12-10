import Togepi
open Lean (Json ToJson toJson JsonNumber)
open Togepi

namespace Tests.Generated.V1

structure WidgetSpecParts where
  count : Int

instance : ToJson WidgetSpecParts where
  toJson value := compactObject [("count", toJson value.count)]

def WidgetSpecParts.violations (value : WidgetSpecParts) : List String :=
  (Cel.check (Cel.map2 (fun first second => decide (first >= second)) (some value.count) (some (1 : Int))) "spec.parts.count: count must be positive")

/-- How big the widget is. -/
inductive WidgetSpecSize where
  | Small
  | Large

instance : ToJson WidgetSpecSize where
  toJson
    | .Small => Json.str "Small"
    | .Large => Json.str "Large"

instance : ToString WidgetSpecSize where
  toString
    | .Small => "Small"
    | .Large => "Large"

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

def WidgetSpec.violations (value : WidgetSpec) : List String :=
  (Cel.check ((some value.labels).bind fun collection => Cel.all collection.keys fun element1 => ((Cel.map2 Cel.startsWith (some element1) (some "reserved/")).map (!·))) "spec.labels: label keys under reserved/ belong to the operator") ++
    (value.parts.entries.flatMap fun (_, element) => WidgetSpecParts.violations element)

/-- A widget. Comments like - / must not break docs. -/
structure Widget (scope : Namespace) where
  spec : WidgetSpec

instance : ToJson (Widget scope) where
  toJson value := compactObject [("spec", toJson value.spec)]

instance : Validations Widget := ⟨fun value =>
  (Cel.check (Cel.map2 (· == ·) ((some value.spec).map fun parent => parent.replicas.isSome) ((some value.spec).map fun parent => parent.enabled.isSome)) "spec: replicas and enabled must be set together") ++
    (Cel.check (Cel.or (Cel.or (Cel.map2 (· != ·) ((some value.spec).bind fun parent => ((some parent.size).map toString)) (some "Small")) (((some value.spec).map fun parent => parent.replicas.isSome).map (!·))) (Cel.map2 (fun first second => decide (first <= second)) ((some value.spec).bind fun parent => parent.replicas) (some (3 : Int)))) "spec: small widgets run at most 3 replicas") ++
    (Cel.check (Cel.or (((some value.spec).map fun parent => parent.type.isSome).map (!·)) (Cel.map2 (fun element elements => elements.contains element) ((some value.spec).bind fun parent => parent.type) ([(some "spur"), (some "helical")].mapM id))) "spec: failed rule: !has(self.type) || self.type in ['spur', 'helical']") ++
    (WidgetSpec.violations value.spec)⟩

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
