module

public import Togepi.Placement
public import Togepi.Codegen
public import Togepi.Resolve

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

namespace Values

def object? (schema : Json) : Option Json := if schema matches .obj _ then some schema else none

def types (schema : Json) : List String :=
  let named := match Codegen.obj? schema "type" with
    | some (.str type) => [type]
    | some (.arr types) => types.toList.filterMap fun type => (Json.getStr? type).toOption
    | _ => if (Codegen.obj? schema "properties").isSome then ["object"]
      else if (Codegen.obj? schema "enum").isSome then ["string"] else []
  named.filter (· != "null")

def ambiguous : Json := Json.mkObj [("ambiguous", .bool true)]

def known (schema : Json) : List (String × Json) :=
  match Codegen.obj? schema "known" with
  | some (.obj fields) => fields.toList
  | _ => []

partial def normalize (document : Json) (followed : List String) (schema : Json) : Json :=
  match Codegen.str? schema "$ref" with
  | some reference =>
    if followed.contains reference || !reference.startsWith "#/" then .null else
    let target := ((reference.drop 2).toString.splitOn "/").foldlM (init := document) fun json name =>
      (json.getObjVal? ((name.replace "~1" "/").replace "~0" "~")).toOption
    (target.map (normalize document (reference :: followed))).getD .null
  | none =>
    let normalized := normalize document followed
    let described := ((Codegen.str? schema "description").map (("description", Json.str ·))).toList
    match types schema with
    | ["string"] =>
      let values := (schema.getObjValAs? (List String) "enum").toOption
      if values.isNone && (Codegen.obj? schema "enum").isSome then .null else
      Json.mkObj ([("type", .str "string")] ++ (values.map (("enum", toJson ·))).toList ++ described)
    | ["array"] => Json.mkObj ([("type", .str "array"), ("items", normalized (schema.getObjValD "items"))] ++ described)
    | ["object"] =>
      let properties := Json.mkObj ((Codegen.properties schema).map fun (name, property) => (name, normalized property))
      let patterned := match Codegen.obj? schema "patternProperties" with
        | some (.obj patterns) => match patterns.toList with
          | [(".*", values)] => some values
          | _ => none
        | _ => none
      let additional := patterned.getD (schema.getObjValD "additionalProperties")
      let closed := additional == .bool false && (Codegen.obj? schema "patternProperties").isNone
      Json.mkObj ([("type", .str "object"), ("known", properties)]
        ++ (if closed then [("properties", properties), ("required", toJson (Codegen.required schema))] else [])
        ++ ((object? additional).map fun values => ("additionalProperties", normalized values)).toList ++ described)
    | [type] => Json.mkObj ([("type", .str type)] ++ described)
    | several@(_ :: _) =>
      if several.length == 2 && several.contains "integer" && several.contains "string"
      then Json.mkObj ([("x-kubernetes-int-or-string", .bool true)] ++ described)
      else if several.all ["string", "boolean", "integer", "number"].contains then Json.mkObj ([("x-togepi-type", .str "Scalar")] ++ described)
      else ambiguous
    | [] =>
      let alternatives := ["anyOf", "oneOf", "allOf"].flatMap fun key => (schema.getObjValAs? (List Json) key).toOption.getD []
      match (alternatives.map normalized).eraseDups with
      | [alternative] => alternative
      | [] => .null
      | _ => ambiguous

def graft (schema part : Json) : List String → Json
  | [] => part
  | name :: rest =>
    let fields := known schema
    let inner := graft ((fields.lookup name).getD .null) part rest
    let update (key : String) (schema : Json) :=
      schema.setObjVal! key (Json.mkObj ((fields.filter (·.1 != name)) ++ [(name, inner)]))
    let schema := (object? schema).getD (Json.mkObj [("type", .str "object")])
    update "known" (if (Codegen.obj? schema "properties").isSome then update "properties" schema else schema)

def fieldsOf (shape : Shape) (schema : Json) : List (String × Shape × Json) :=
  let described := known schema
  let names := described.map (·.1) ++ (if (Codegen.obj? schema "properties").isSome then [] else
    (shape.fields.map (·.1)).filter fun field => !described.any (·.1 == field))
  (names.mergeSort (· ≤ ·)).map fun field =>
    (field, (shape.fields.lookup field).getD .empty, (described.lookup field).getD .null)

def isRecord (shape : Shape) (schema : Json) : Bool :=
  !Codegen.bool? schema "inferred" && (!(Codegen.properties schema).isEmpty ||
    !shape.opened && !(shape.fields.isEmpty && (known schema).isEmpty) && (schema == .null || schema == ambiguous
      || Codegen.str? schema "type" == some "object" && (Codegen.obj? schema "additionalProperties").isNone))

partial def untyped (shape : Shape) (schema : Json) (path : List String := []) : List (List String × Json) :=
  (fieldsOf shape schema).flatMap fun (field, shape, schema) =>
    if isRecord shape schema then untyped shape schema (path ++ [field]) else
    let loose (schema : Json) := schema == .null || Codegen.str? schema "type" == some "object"
      && (Codegen.obj? schema "additionalProperties").isNone && !Schemas.isStructure schema
    let listed := Codegen.str? schema "type" == some "array" && (loose (schema.getObjValD "items") || schema.getObjValD "items" == ambiguous)
    if loose schema || listed then [(path ++ [field], schema)] else []

partial def defaults (package : Helm.Package) : Json :=
  let children := Json.mkObj (package.children.map fun child => (child.name, defaults child))
  over children package.values
where
  over (below above : Json) : Json :=
    match below, above with
    | .obj fields, .obj others => Json.mkObj ((fields.toList.filter fun (key, _) => !others.contains key)
        ++ others.toList.map fun (key, value) => (key, over ((fields.get? key).getD .null) value))
    | below, .null => below
    | _, above => above

def inferred (schemas : Schemas) (package : Helm.Package) (pages : List String) (shape : Shape) (schema : Json) : Json :=
  let values := defaults package
  let default (path : List String) : Json := path.foldl (fun json name => json.getObjValD name) values
  let evidence := (pages.flatMap (Placement.evidenceIn schemas fun path => (default path).getStr?.toOption))
    |>.foldl (init := (∅ : Std.HashMap (List String) (List Placement.Evidence))) fun known (path, evidence) =>
      known.insert path (evidence :: known.getD path [])
  let names := schemas.definitionNames
  let switches := package.all.flatMap fun (path, chart) => chart.conditions.map (path.dropLast ++ ·) ++ chart.tags.map (["tags", ·])
  (untyped shape schema).foldl (init := schema) fun known (path, declared) =>
    let found := Placement.decide schemas (default path) (evidence.getD path [])
    match if switches.contains path then some (Placement.ofType "boolean") else found with
    | none => known
    | some found =>
      let found := schemas.typed names found
      let agrees := match Codegen.str? declared "type" with
        | some "array" => Codegen.str? found "type" == some "array"
        | some _ => (Codegen.str? found "type").all (· == "object")
        | none => true
      let described := (Codegen.str? declared "description").map Json.str
      if agrees then graft known ((described.map (found.setObjVal! "description" ·)).getD found) path else known

open Codegen in
partial def record (name : String) (shape : Shape) (schema : Json) (path : String) : GenM Unit := do
  let fields ← (fieldsOf shape schema).mapM fun (field, shape, schema) => do
    return (field, schema, ← fieldType name field shape schema s!"{path}.{field}")
  let declarations := fields.map fun (field, schema, type) =>
    s!"{docComment "  " (str? schema "description")}  {identifier field} : Option {parenthesized type.type} := none\n"
  let renders := fields.map fun (field, _, type) =>
    let value := s!"value.{identifier field}"
    s!"optionalField {literal field} {if type.custom then s!"({value}.map fun value => {type.render "value"})" else value}"
  emit s!"{docComment "" (str? schema "description")}structure {name} where\n{String.join declarations}\ninstance : ToJson {name} where\n  toJson value := Json.mkObj ([\n    {",\n    ".intercalate renders}].filterMap id)\n"
where
  fieldType (owner field : String) (shape : Shape) (schema : Json) (path : String) : GenM FieldType := do
    let plain := field.map fun c => if c.isAlphanum then c else '-'
    if isRecord shape schema then
      let name ← freshName (owner ++ pascal plain)
      record name shape schema path
      return { type := name }
    Codegen.fieldType owner plain schema path

end Values

structure ValuesModule where
  source : String
  definitions : List String

/-- A structure for each named schema, with `$ref`s into the document resolved. -/
def Codegen.schemaModule (moduleName version : String) (document : Json) (schemas : List (String × Json)) : String :=
  let generate : Codegen.GenM Unit := schemas.forM fun (name, schema) => do
    let schema := Values.normalize document [] schema
    let generated ← match (schema.getObjValAs? (List String) "enum").toOption with
      | some values@(_ :: _) => pure (← Codegen.enumType name schema values "").type
      | _ => pure (← Codegen.structType name schema [] "").1
    unless generated == name do Codegen.emit s!"abbrev {name} := {generated}\n"
  let ((), state) := generate.run { anywhere := true }
  s!"import Togepi\nopen Lean (Json ToJson toJson FromJson fromJson? JsonNumber)\nopen Togepi\n\nnamespace {moduleName}\n\n" ++
  s!"def version : String := {Codegen.literal version}\n\n{"\n".intercalate state.declarations.toList}\nend {moduleName}\n"

def Codegen.valuesModule (moduleName : String) (package : Helm.Package) (schemas : Schemas) : Except String ValuesModule := do
  let { shape, pages } ← Reader.readPackage package
  let declared := package.all.foldl (init := Json.null) fun schema (path, chart) =>
    if chart.schema == .null then schema else Values.graft schema (Values.normalize chart.schema [] chart.schema) path
  let schema := Values.inferred schemas package pages shape declared
  let ((), state) := (Values.record "Values" shape schema "").run { names := ["Values"], anywhere := true }
  let definitions := (Schemas.definitionsUsed schema).eraseDups
  return {
    definitions
    source := s!"import Togepi\n{if definitions.isEmpty then "" else "import Vendor.Schemas.Kubernetes\n"}open Lean (Json ToJson toJson FromJson fromJson? JsonNumber)\nopen Togepi\n\nnamespace {moduleName}\n\n{"\n".intercalate state.declarations.toList}\nend {moduleName}\n" }

def unpacked (archive target : System.FilePath) : IO Bool := do
  if ← target.pathExists then return true
  let incomplete := target.addExtension "incomplete"
  if ← incomplete.pathExists then IO.FS.removeDirAll incomplete
  IO.FS.createDirAll incomplete
  let output ← IO.Process.output { cmd := "tar", args := #["-xzf", archive.toString, "-C", incomplete.toString] }
  if output.exitCode == 0 then IO.FS.rename incomplete target else IO.FS.removeDirAll incomplete
  return output.exitCode == 0

def chartDirectories (directory : System.FilePath) : IO (List System.FilePath) := do
  unless ← directory.pathExists do return []
  let entries := ((← directory.readDir).map (·.path)).qsort (·.toString < ·.toString)
  entries.toList.filterM fun path => (path / "Chart.yaml").pathExists

def yamlFile (path : System.FilePath) (plainAsText := false) : IO Json := do
  if !(← path.pathExists) then return .null
  let text ← IO.FS.readFile path
  let parsed := if plainAsText then return ((← Yaml.parse text (plainAsText := true)).head?).getD .null else Helm.readYaml text
  IO.ofExcept (parsed.mapError (IO.userError s!"{path}: {·}"))

def goMetadata (metadata : Json) : Json :=
  let text (key : String) : Json := .str ((metadata.getObjValAs? String key).toOption.getD "")
  let kept (key : String) : Json := metadata.getObjValD key
  Json.mkObj
    [ ("Name", text "name"), ("Version", text "version"), ("AppVersion", text "appVersion"), ("Type", text "type")
    , ("Description", text "description"), ("Home", text "home"), ("Icon", text "icon"), ("KubeVersion", text "kubeVersion")
    , ("APIVersion", text "apiVersion"), ("Annotations", kept "annotations"), ("Keywords", kept "keywords"), ("Sources", kept "sources")
    , ("Maintainers", kept "maintainers"), ("Deprecated", .bool (kept "deprecated" == .bool true)) ]

partial def readChart (directory : System.FilePath) (name : Option String := none) (conditions : List (List String) := [])
    (tags : List String := []) : IO Helm.Package := do
  let relative (file : System.FilePath) := (file.toString.drop (directory.toString.length + 1)).toString
  let paths := (← directory.walkDir (enter := fun file => pure (file != directory / "charts"))).qsort (·.toString < ·.toString)
  let mut templates := []
  let mut definitions := []
  let mut files := []
  let mut crds := []
  for file in paths do
    if ← file.isDir then continue
    let path := relative file
    let bytes ← IO.FS.readBinFile file
    let text := (String.fromUTF8? bytes).getD (Helm.binaryMark ++ base64 bytes)
    if path.startsWith "templates/" then
      let parsed ← IO.ofExcept ((Template.parse text).mapError (IO.userError s!"{path}: {·}"))
      templates := templates ++ [(path, parsed.nodes)]
      definitions := definitions ++ parsed.definitions.reverse.map fun (name, body) => (s!"{path}\x00{name}", body)
    else
      if path.startsWith "crds/" && (path.endsWith ".yaml" || path.endsWith ".yml") then
        let parsed := (Helm.pieces text).filter (!Helm.blank ·) |>.mapM Helm.readYaml
        crds := crds ++ (← IO.ofExcept (parsed.mapError (IO.userError s!"{path}: {·}")))
      files := files ++ [(path, text)]
  let metadata ← yamlFile (directory / "Chart.yaml") (plainAsText := true)
  let dependencies ← [directory / "Chart.yaml", directory / "requirements.yaml"].flatMapM fun file => do
    return ((← yamlFile file).getObjValAs? (List Json) "dependencies").toOption.getD []
  if dependencies.any fun dependency => (Codegen.obj? dependency "import-values").isSome then
    throw <| .userError "togepi doesn't support import-values yet"
  let schemaFile := directory / "values.schema.json"
  let schema ← if ← schemaFile.pathExists then
      IO.ofExcept ((Json.parse (← IO.FS.readFile schemaFile)).mapError (IO.userError s!"{schemaFile}: {·}"))
    else pure .null
  let nested := directory / "charts"
  let mut directories ← chartDirectories nested
  if ← nested.pathExists then
    for entry in ← nested.readDir do
      if entry.fileName.endsWith ".tgz" then
        let target := nested / s!"{entry.fileName}.unpacked"
        if ← unpacked entry.path target then directories := directories ++ (← chartDirectories target)
  let children ← directories.flatMapM fun child => do
    let some name := Codegen.str? (← yamlFile (child / "Chart.yaml")) "name" | return []
    let declared := dependencies.filter (Codegen.str? · "name" == some name)
    if declared.isEmpty then return [← readChart child]
    declared.mapM fun dependency =>
      let conditions := (((Codegen.str? dependency "condition").getD "").splitOn ",").filterMap fun condition =>
        let condition := condition.trimAscii.toString
        if condition.isEmpty then none else some (condition.splitOn ".")
      readChart child (Codegen.str? dependency "alias") conditions ((dependency.getObjValAs? (List String) "tags").toOption.getD [])
  let content := (Json.arr ((templates.map (·.2) ++ definitions.map (·.2)).flatten.map Template.Node.toJson).toArray).compress
  let names := content.splitOn ".yaml\""  |>.map fun part => ((part.splitOn "/").getLast?.getD "")
  templates := templates.map fun (path, nodes) =>
    if names.contains ((Helm.baseName path).dropEnd 5).toString then (path, nodes) else (path, (Helm.separated true true nodes).1)
  let usesFiles := content.contains "\"Files\""
  let name := name.getD ((Codegen.str? metadata "name").getD "")
  return { name, metadata := (goMetadata metadata).setObjVal! "Name" name
           values := ← yamlFile (directory / "values.yaml"), schema, conditions, tags, templates, definitions
           files := if usesFiles then files else [], crds, children }

def chartPackage (archive cache : System.FilePath) : IO (Option Helm.Package) := do
  let directory := cache / "charts" / archive.fileName.getD "chart"
  unless ← unpacked archive directory do return none
  let [chart] ← chartDirectories directory | return none
  return some (← readChart chart)

end Togepi
