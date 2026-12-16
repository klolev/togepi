module

public import Togepi.Schema

@[expose] public section

open Lean (Json toJson)

namespace Togepi

namespace Schemas

def referenced? (schema : Json) : Option String :=
  (Codegen.str? schema "$ref").map fun reference => (reference.drop "#/definitions/".length).toString

partial def resolved (schemas : Schemas) (schema : Json) : Json :=
  match referenced? schema with
  | some name => ((schemas.definition? name).map (resolved schemas)).getD .null
  | none => schema

def definitionNames (schemas : Schemas) : List String :=
  match schemas.definitions with
  | .obj fields => fields.toList.map (·.1)
  | _ => []

def typeName (names : List String) (definition : String) : String :=
  let parts := definition.splitOn "."
  let short := parts.getLastD definition
  let usual := definition.startsWith "io.k8s.api.core.v1." || definition.startsWith "io.k8s.apimachinery.pkg.apis.meta.v1."
  if usual || names.all fun other => other == definition || !other.endsWith s!".{short}" then Codegen.pascal short
  else String.join ((parts.drop (parts.length - 3)).map Codegen.pascal)

def isStructure (schema : Json) : Bool := !(Codegen.properties schema).isEmpty

partial def typed (schemas : Schemas) (names : List String) (schema : Json) (inside : List String := []) : Json :=
  let intOrString := Json.mkObj [("x-kubernetes-int-or-string", .bool true)]
  let inner (schema : Json) := typed schemas names schema inside
  match referenced? schema with
  | some "io.k8s.apimachinery.pkg.api.resource.Quantity" => intOrString
  | some name =>
    let definition := (schemas.definition? name).getD .null
    if inside.contains name then Json.mkObj []
    else if isStructure definition then Json.mkObj [("x-togepi-type", .str s!"Vendor.Kubernetes.{typeName names name}"), ("x-togepi-definition", .str name)]
    else typed schemas names definition (name :: inside)
  | none =>
    if (Codegen.obj? schema "x-togepi-type").isSome then schema
    else if Codegen.bool? schema "x-kubernetes-int-or-string" || Codegen.str? schema "format" == some "int-or-string" then intOrString
    else if Codegen.bool? schema "x-kubernetes-preserve-unknown-fields" then Json.mkObj []
    else match Codegen.str? schema "type" with
    | some "object" =>
      if isStructure schema then
        let fields := Json.mkObj ((Codegen.properties schema).map fun (name, schema) => (name, inner schema))
        Json.mkObj [("type", .str "object"), ("inferred", .bool true), ("properties", fields)]
      else match Codegen.obj? schema "additionalProperties" with
        | some values@(.obj _) => Json.mkObj [("type", .str "object"), ("additionalProperties", inner values)]
        | _ => Json.mkObj []
    | some "array" => Json.mkObj [("type", .str "array"), ("items", inner (schema.getObjValD "items"))]
    | some "string" =>
      let values := ((schema.getObjValAs? (List String) "enum").toOption.getD []).filter (!·.isEmpty)
      Json.mkObj ([("type", .str "string")] ++ if values.isEmpty then [] else [("enum", toJson values)])
    | some type => Json.mkObj [("type", .str type)]
    | none => Json.mkObj []

partial def definitionsUsed : Json → List String
  | .obj fields => ((fields.get? "x-togepi-definition").bind (·.getStr?.toOption)).toList ++ fields.toList.flatMap (definitionsUsed ·.2)
  | .arr items => items.toList.flatMap definitionsUsed
  | _ => []

partial def ordered (schemas : Schemas) (names : List String) (wanted : List String) : List (String × List (String × Json)) :=
  (wanted.foldl (init := []) (visit [])).reverse
where
  visit (inside : List String) (done : List (String × List (String × Json))) (name : String) : List (String × List (String × Json)) :=
    if inside.contains name || done.any (·.1 == name) then done else
    let fields := (Codegen.properties ((schemas.definition? name).getD .null)).map fun (field, schema) =>
      (field, acyclic (name :: inside) (schemas.typed names schema))
    (name, fields) :: (fields.flatMap (definitionsUsed ·.2)).foldl (visit (name :: inside)) done
  acyclic (inside : List String) : Json → Json
    | .obj fields =>
      if ((fields.get? "x-togepi-definition").bind (·.getStr?.toOption)).any inside.contains then Json.mkObj []
      else Json.mkObj (fields.toList.map fun (key, value) => (key, acyclic inside value))
    | value => value

def typesModule (schemas : Schemas) (wanted : List String) : String :=
  let names := schemas.definitionNames
  let emitAll : Codegen.GenM Unit := do
    for (definition, fields) in schemas.ordered names wanted do
      let name := typeName names definition
      let fields ← fields.mapM fun (field, schema) => return (field, schema, ← Codegen.fieldType name field schema field)
      Codegen.emit (Codegen.structSource name "" none fields [])
  let ((), state) := emitAll.run { names := [] }
  s!"import Togepi\nopen Lean (Json ToJson toJson FromJson fromJson? JsonNumber)\nopen Togepi\n\nnamespace Vendor.Kubernetes\n\n{"\n".intercalate state.declarations.toList}\nend Vendor.Kubernetes\n"

end Schemas

end Togepi
