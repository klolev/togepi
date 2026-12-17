import Togepi
open Lean (Json ToJson toJson FromJson fromJson? JsonNumber)
open Togepi

namespace Tests.Generated.V1

structure WidgetSpecParts where
  count : Int

instance : ToJson WidgetSpecParts where
  toJson value := compactObject [("count", toJson value.count)]

instance : FromJson WidgetSpecParts where
  fromJson? json := return { count := ← Decode.required json "count" }

def WidgetSpecParts.violations (value : WidgetSpecParts) : List String :=
  (Cel.check (Cel.map2 (fun first second => decide (first <= second)) ((some value).bind fun parent => (some parent.count)) (some (100 : Int))) "spec.parts: a part comes at most 100 times") ++
    (Cel.check (Cel.map2 (fun first second => decide (first >= second)) (some value.count) (some (1 : Int))) "spec.parts.count: count must be positive")

def WidgetSpecParts.transitions (old value : WidgetSpecParts) : List String :=
  (Cel.check (Cel.map2 (fun first second => decide (first >= second)) ((some value).bind fun parent => (some parent.count)) ((some old).bind fun parent => (some parent.count))) "spec.parts: parts can't shrink")

/-- How big the widget is. -/
inductive WidgetSpecSize where
  | Small
  | Large

instance : ToJson WidgetSpecSize where
  toJson
    | .Small => Json.str "Small"
    | .Large => Json.str "Large"

instance : FromJson WidgetSpecSize where
  fromJson?
    | .str "Small" => pure .Small
    | .str "Large" => pure .Large
    | _ => .error "expected one of Small, Large"

instance : ToString WidgetSpecSize where
  toString
    | .Small => "Small"
    | .Large => "Large"

structure WidgetSpec where
  address : Option String := none
  choice : Option Json := none
  enabled : Option Bool := none
  labels : KeyMap String := {}
  limits : KeyMap IntOrString := {}
  matrix : List (List Int) := []
  parts : KeyMap WidgetSpecParts := {}
  port : Option IntOrString := none
  ratio : Option JsonNumber := none
  replicas : Option Int := none
  settings : Option Json := none
  /-- How big the widget is. -/
  size : WidgetSpecSize
  timeout : Option String := none
  type : Option String := none

instance : ToJson WidgetSpec where
  toJson value := compactObject [("address", toJson value.address), ("choice", toJson value.choice), ("enabled", toJson value.enabled), ("labels", value.labels.toJsonWith toJson), ("limits", value.limits.toJsonWith toJson), ("matrix", toJson value.matrix), ("parts", value.parts.toNamedList "name"), ("port", toJson value.port), ("ratio", toJson value.ratio), ("replicas", toJson value.replicas), ("settings", toJson value.settings), ("size", toJson value.size), ("timeout", toJson value.timeout), ("type", toJson value.type)]

instance : FromJson WidgetSpec where
  fromJson? json := return { address := ← Decode.optional json "address", choice := ← Decode.optional json "choice", enabled := ← Decode.optional json "enabled", labels := ← Decode.withDefault json "labels" {}, limits := ← Decode.withDefault json "limits" {}, matrix := ← Decode.withDefault json "matrix" [], parts := ← Decode.named "name" json "parts", port := ← Decode.optional json "port", ratio := ← Decode.optional json "ratio", replicas := ← Decode.optional json "replicas", settings := ← Decode.optional json "settings", size := ← Decode.required json "size", timeout := ← Decode.optional json "timeout", type := ← Decode.optional json "type" }

def WidgetSpec.violations (value : WidgetSpec) : List String :=
  (Cel.check (Cel.map2 (· == ·) ((some value).map fun parent => parent.replicas.isSome) ((some value).map fun parent => parent.enabled.isSome)) "spec: replicas and enabled must be set together") ++
    (Cel.check (Cel.or (Cel.or (Cel.map2 (· != ·) ((some value).bind fun parent => ((some parent.size).map toString)) (some "Small")) (((some value).map fun parent => parent.replicas.isSome).map (!·))) (Cel.map2 (fun first second => decide (first <= second)) ((some value).bind fun parent => parent.replicas) (some (3 : Int)))) "spec: small widgets run at most 3 replicas") ++
    (Cel.check (Cel.or (((some value).map fun parent => parent.type.isSome).map (!·)) (Cel.map2 (fun element elements => elements.contains element) ((some value).bind fun parent => parent.type) ([(some "spur"), (some "helical")].mapM id))) "spec: failed rule: !has(self.type) || self.type in ['spur', 'helical']") ++
    (Cel.check (Cel.or (((some value).map fun parent => parent.type.isSome).map (!·)) (((some value).bind fun parent => parent.type).map (Cel.matchesRegex (Regex.Data.Expr.group   0   (Regex.Data.Expr.concat     (Regex.Data.Expr.concat       (Regex.Data.Expr.concat (Regex.Data.Expr.anchor (Regex.Data.Anchor.start)) (Regex.Data.Expr.char 's'))       (Regex.Data.Expr.concat         (Regex.Data.Expr.classes (Regex.Data.Classes.atom (Regex.Data.Class.range 'a' 'z')))         (Regex.Data.Expr.star           true           (Regex.Data.Expr.classes (Regex.Data.Classes.atom (Regex.Data.Class.range 'a' 'z'))))))     (Regex.Data.Expr.anchor (Regex.Data.Anchor.eos))))))) "spec: types start with s") ++
    (if value.address.isSome then (Cel.check (value.address.map Cel.isIP) "spec.address: address must be an IP address") else []) ++
    (Cel.check ((some value.labels).bind fun collection => Cel.all collection.keys fun element1 => ((Cel.map2 Cel.startsWith (some element1) (some "reserved/")).map (!·))) "spec.labels: label keys under reserved/ belong to the operator") ++
    (Cel.check ((some value.labels).bind fun collection => Cel.all collection.keys fun element1 => (((some element1).map (Cel.matchesRegex (Regex.Data.Expr.group   0   (Regex.Data.Expr.concat     (Regex.Data.Expr.concat       (Regex.Data.Expr.concat         (Regex.Data.Expr.concat           (Regex.Data.Expr.concat             (Regex.Data.Expr.concat               (Regex.Data.Expr.concat                 (Regex.Data.Expr.concat                   (Regex.Data.Expr.concat                     (Regex.Data.Expr.concat                       (Regex.Data.Expr.concat                         (Regex.Data.Expr.concat                           (Regex.Data.Expr.concat                             (Regex.Data.Expr.anchor (Regex.Data.Anchor.start))                             (Regex.Data.Expr.alternate                               (Regex.Data.Expr.group                                 1                                 (Regex.Data.Expr.concat                                   (Regex.Data.Expr.star                                     true                                     (Regex.Data.Expr.classes                                       (Regex.Data.Classes.complement                                         (Regex.Data.Classes.atom (Regex.Data.Class.single '/')))))                                   (Regex.Data.Expr.classes (Regex.Data.Classes.atom (Regex.Data.Class.single '.')))))                               (Regex.Data.Expr.epsilon)))                           (Regex.Data.Expr.char 'e'))                         (Regex.Data.Expr.char 'x'))                       (Regex.Data.Expr.char 'a'))                     (Regex.Data.Expr.char 'm'))                   (Regex.Data.Expr.char 'p'))                 (Regex.Data.Expr.char 'l'))               (Regex.Data.Expr.char 'e'))             (Regex.Data.Expr.classes (Regex.Data.Classes.atom (Regex.Data.Class.single '.'))))           (Regex.Data.Expr.char 'c'))         (Regex.Data.Expr.char 'o'))       (Regex.Data.Expr.char 'm'))     (Regex.Data.Expr.char '/'))))).map (!·))) "spec.labels: label keys under example.com/ belong to the operator") ++
    (Cel.check ((some value.labels).bind fun collection => Cel.all collection.keys fun element1 => (((some element1).map fun text => !Cel.qualifiedName text).map (!·))) "spec.labels: label keys must be qualified names") ++
    (Cel.check (Cel.map2 (fun first second => decide (first <= second)) (((some value.labels).bind fun collection => collection.keys.mapM fun element1 => (Cel.map2 (· + ·) ((some element1).map Cel.utf8Size) (((Cel.map2 (fun values key => values.entries.lookup key) (some value.labels) (some element1)).bind id).map Cel.utf8Size))).map List.sum) (some (120 : Int))) "spec.labels: labels total at most 120 bytes") ++
    (Cel.check (Cel.map2 (fun first second => decide (first <= second)) (((some value.labels).bind fun collection => Cel.filter collection.keys fun element1 => (Cel.map2 Cel.startsWith (some element1) (some "team"))).map fun value => (value.length : Int)) (some (1 : Int))) "spec.labels: at most one team label") ++
    (value.labels.entries.flatMap fun (_, element) => (Cel.check (Cel.map2 (fun first second => decide (first <= second)) ((some element).map fun value => (value.length : Int)) (some (63 : Int))) "spec.labels: label values are at most 63 characters")) ++
    (value.limits.entries.flatMap fun (_, element) => (element.quantityProblems "spec.limits")) ++
    (value.matrix.flatMap fun element => (Cel.check (Cel.map2 (fun first second => decide (first > second)) ((some element).map fun value => (value.length : Int)) (some (0 : Int))) "spec.matrix: matrix rows can't be empty")) ++
    (value.parts.entries.flatMap fun (_, element) => WidgetSpecParts.violations element) ++
    (if value.timeout.isSome then (Cel.check (Cel.map2 (fun first second => decide (first <= second)) ((value.timeout.bind Cel.parseDuration).map (·.tdiv 1000000000)) (some (60 : Int))) "spec.timeout: timeout is at most a minute") else [])

def WidgetSpec.transitions (old value : WidgetSpec) : List String :=
  (Cel.check (Cel.map2 (· == ·) ((some value).bind fun parent => parent.type) ((some old).bind fun parent => parent.type)) "spec: type is immutable") ++
    (Cel.matched old.labels value.labels fun previous element => (Cel.check (Cel.or (Cel.map2 (· == ·) (some element) (some previous)) ((Cel.map2 Cel.startsWith (some element) (some "fixed-")).map (!·))) "spec.labels: fixed label values can't change")) ++
    (Cel.matched old.parts value.parts WidgetSpecParts.transitions) ++
    (if old.replicas.isSome && value.replicas.isSome then (Cel.check (Cel.map2 (fun first second => decide (first >= second)) value.replicas old.replicas) "spec.replicas: replicas can only grow") else [])

/-- A widget. Comments like - / must not break docs. -/
structure Widget (scope : Namespace) where
  spec : WidgetSpec

instance : ToJson (Widget scope) where
  toJson value := compactObject [("spec", toJson value.spec)]

instance : FromJson (Widget scope) where
  fromJson? json := return { spec := ← Decode.required json "spec" }

instance : Validations Widget := ⟨fun _name value =>
  (Cel.check ((some value).map fun _ => true) "a widget needs a spec") ++
    (Cel.check (Cel.map2 (fun first second => decide (first <= second)) ((some _name).map fun value => (value.length : Int)) (some (12 : Int))) "widget names are at most 12 characters") ++
    (WidgetSpec.violations value.spec)⟩

instance : Transitions Widget where
  violations _name json value :=
    match Decode.like value json with
    | .ok old =>
      (WidgetSpec.transitions old.spec value.spec)
    | .error message => [s!"the deployed object doesn't fit this version's types: {message}"]
  prune := some fun json => toJson <$> (fromJson? json : Except String (Widget default))

instance : Origin Widget := ⟨some "2.0.0"⟩

instance : Kind Widget := ⟨⟨"example.com", "v1", "Widget"⟩⟩

instance (priority := low) : Readiness Widget := ⟨some (.condition "Ready")⟩

def customWidget : CustomKind := .of ⟨"example.com", "v1", "Widget"⟩ Widget

end Tests.Generated.V1

namespace Tests.Generated.«2.0.0».V1

abbrev Widget := Tests.Generated.V1.Widget

end Tests.Generated.«2.0.0».V1

namespace Tests.Generated.V2beta1

structure WidgetSpec where
  size : Option String := none

instance : ToJson WidgetSpec where
  toJson value := compactObject [("size", toJson value.size)]

instance : FromJson WidgetSpec where
  fromJson? json := return { size := ← Decode.optional json "size" }

structure Widget (scope : Namespace) where
  spec : Option WidgetSpec := none

instance : ToJson (Widget scope) where
  toJson value := compactObject [("spec", toJson value.spec)]

instance : FromJson (Widget scope) where
  fromJson? json := return { spec := ← Decode.optional json "spec" }

instance : Transitions Widget where
  violations _ _ _ := []
  prune := some fun json => toJson <$> (fromJson? json : Except String (Widget default))

instance : Origin Widget := ⟨some "2.0.0"⟩

instance : Kind Widget := ⟨⟨"example.com", "v2beta1", "Widget"⟩⟩

def customWidget : CustomKind := .of ⟨"example.com", "v2beta1", "Widget"⟩ Widget

end Tests.Generated.V2beta1

namespace Tests.Generated.«2.0.0».V2beta1

abbrev Widget := Tests.Generated.V2beta1.Widget

end Tests.Generated.«2.0.0».V2beta1
