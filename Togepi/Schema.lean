module

public import Togepi.Core.Object
public import Togepi.Codegen
public import Togepi.Core.Quantity

@[expose] public section

open Lean (Json JsonNumber)

namespace Togepi

structure Schemas where
  definitions : Json
  kinds : List (GVK × Json)
  scopes : List (GVK × String) := []

namespace Schemas

def published : String := include_str "../Vendored/Kubernetes/schemas.json"

def builtin : Except String Schemas := do
  let definitions ← (← Json.parse published).getObjVal? "definitions"
  let .obj entries := definitions | throw "the Kubernetes schemas aren't an object"
  return { definitions, kinds := entries.toList.flatMap fun (_, schema) =>
    ((schema.getObjValAs? (List Json) "kinds").toOption.getD []).filterMap fun kind => do
      return (⟨← Codegen.str? kind "group", ← Codegen.str? kind "version", ← Codegen.str? kind "kind"⟩, schema) }

def withDefinitions (schemas : Schemas) (crds : List Json) : Schemas :=
  let versions := crds.flatMap fun crd =>
    let spec := crd.getObjValD "spec"
    ((spec.getObjValAs? (List Json) "versions").toOption.getD []).filterMap fun version => do
      return ((⟨← Codegen.str? spec "group", ← Codegen.str? version "name", ← Codegen.str? (spec.getObjValD "names") "kind"⟩ : GVK),
        (Codegen.str? spec "scope").getD "Namespaced", (Codegen.obj? version "schema").bind (Codegen.obj? · "openAPIV3Schema"))
  { schemas with
    kinds := schemas.kinds ++ versions.filterMap fun (gvk, _, schema) => schema.map (gvk, ·)
    scopes := schemas.scopes ++ versions.map fun (gvk, scope, _) => (gvk, scope) }

partial def undescribed : Json → Json
  | .obj fields => Json.mkObj (fields.toList.filterMap fun (key, value) =>
      if key == "description" && value matches .str _ then none else some (key, undescribed value))
  | .arr items => .arr (items.map undescribed)
  | value => value

def definitionsSource (crds : List Json) : String :=
  (Json.arr (crds.map fun crd => Json.mkObj [("spec", undescribed (crd.getObjValD "spec"))]).toArray).compress

def load (definitions : String) : Schemas :=
  let schemas := (builtin.toOption).getD ⟨.null, [], []⟩
  schemas.withDefinitions (((Json.parse definitions).bind (·.getArr?)).toOption.map Array.toList |>.getD [])

def definition? (schemas : Schemas) (name : String) : Option Json := Codegen.obj? schemas.definitions name

def isInteger (number : JsonNumber) : Bool := number.mantissa % (10 ^ number.exponent : Nat) == 0

def repeats (schema : Json) (items : List Json) (path : String) : List String :=
  let key (item : Json) : List (String × Json) := ((schema.getObjValAs? (List String) "x-kubernetes-list-map-keys").toOption.getD []).map fun name =>
    let default := (Codegen.obj? ((Codegen.properties (schema.getObjValD "items")).lookup name |>.getD .null) "default").getD
      (if name == "protocol" then "TCP" else .null)
    (name, match item.getObjValD name with | .null => default | value => value)
  let twice {Entry : Type} [BEq Entry] (values : List Entry) := (values.filter fun value => values.count value > 1).eraseDups
  let shown (value : Json) := value.getStr?.toOption.getD value.compress
  match Codegen.str? schema "x-kubernetes-list-type" with
  | some "map" => (twice (items.map key)).map fun fields =>
      s!"{path} has more than one entry with {" and ".intercalate (fields.map fun (name, value) => s!"{name} {shown value}")}"
  | some "set" => (twice items).map fun value => s!"{path} has {shown value} more than once"
  | _ => []

partial def mismatches (schemas : Schemas) (schema value : Json) (path : String := "") : List String :=
  let inside (name : String) := if path.isEmpty then name else s!"{path}.{name}"
  let wrong (expected : String) := [s!"{path} should be {expected}, not {(value.compress.take 60).toString}"]
  let generated := match value with
    | .str text => text.contains generatedValue
    | _ => false
  if value == .null || generated then [] else
  match Codegen.str? schema "$ref" with
  | some "#/definitions/io.k8s.apimachinery.pkg.api.resource.Quantity" => quantity wrong
  | some reference => match schemas.definition? (reference.drop "#/definitions/".length).toString with
    | some schema => mismatches schemas schema value path
    | none => []
  | none =>
  if Codegen.bool? schema "x-kubernetes-int-or-string" || Codegen.str? schema "format" == some "int-or-string" then
    if Codegen.isQuantity schema then quantity wrong else
    match value with
    | .str _ => []
    | .num number => if isInteger number then [] else wrong "an integer or a string"
    | _ => wrong "an integer or a string"
  else
  let allowed := match (schema.getObjValAs? (List Json) "enum").toOption with
    | some values => if values.contains value || value == .str "" then [] else wrong s!"one of {", ".intercalate (values.map (·.compress))}"
    | none => []
  match Codegen.str? schema "type", value with
  | some "string", .str _ | some "boolean", .bool _ | some "number", .num _ => allowed
  | some "string", _ => wrong "a string"
  | some "boolean", _ => wrong "true or false"
  | some "number", _ => wrong "a number"
  | some "integer", .num number => if isInteger number then allowed else wrong "an integer"
  | some "integer", _ => wrong "an integer"
  | some "array", .arr items => repeats schema items.toList path ++ items.toList.zipIdx.flatMap fun (item, index) =>
      mismatches schemas (schema.getObjValD "items") item s!"{path}[{index}]"
  | some "array", _ => wrong "a list"
  | some "object", .obj fields =>
    let properties := Codegen.properties schema
    let embedded := if Codegen.bool? schema "x-kubernetes-embedded-resource" then ["apiVersion", "kind", "metadata"] else []
    let additional := Codegen.obj? schema "additionalProperties"
    let opened := properties.isEmpty || additional == some (.bool true) || Codegen.bool? schema "x-kubernetes-preserve-unknown-fields"
    let missing := (Codegen.required schema).filter fun name =>
      let property := (properties.lookup name).getD .null
      (fields.get? name).getD .null == .null && (Codegen.obj? property "default").isNone
        && !(Codegen.bool? property "nullable" && (fields.get? name).isSome)
    missing.map (fun name => s!"{inside name} is missing") ++ fields.toList.flatMap fun (name, value) =>
      match properties.lookup name, additional with
      | some schema, _ | none, some schema@(.obj _) => mismatches schemas schema value (inside name)
      | none, _ => if opened || embedded.contains name then [] else [s!"{inside name} isn't a known field"]
  | some "object", _ => wrong "an object"
  | _, _ => allowed

where
  quantity (wrong : String → List String) : List String := match value with
    | .str text => Quantity.problems path text
    | .num _ => []
    | _ => wrong "a quantity"

def check (schemas : Schemas) (object : Json) : Option (List String) := do
  let schema ← schemas.kinds.lookup (← Codegen.gvk object)
  let metadata := Json.mkObj [("$ref", .str "#/definitions/io.k8s.apimachinery.pkg.apis.meta.v1.ObjectMeta")]
  let typed := ["apiVersion", "kind", "metadata"].foldl (fun schema name =>
    let field := if name == "metadata" then metadata else Json.mkObj [("type", .str "string")]
    schema.setObjVal! "properties" ((schema.getObjValD "properties").setObjVal! name field)) schema
  return mismatches schemas typed object

end Schemas

end Togepi
