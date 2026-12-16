module

public import Togepi.Chart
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
      let additional := schema.getObjValD "additionalProperties"
      let closed := additional == .bool false && (Codegen.obj? schema "patternProperties").isNone
      Json.mkObj ([("type", .str "object"), ("known", properties)]
        ++ (if closed then [("properties", properties), ("required", toJson (Codegen.required schema))] else [])
        ++ ((object? additional).map fun values => ("additionalProperties", normalized values)).toList ++ described)
    | [type] => Json.mkObj ([("type", .str type)] ++ described)
    | [first, second] =>
      if [first, second].contains "integer" && [first, second].contains "string"
      then Json.mkObj ([("x-kubernetes-int-or-string", .bool true)] ++ described) else .null
    | _ =>
      let alternatives := ["anyOf", "oneOf", "allOf"].flatMap fun key => (schema.getObjValAs? (List Json) key).toOption.getD []
      match (alternatives.map normalized).eraseDups with
      | [alternative] => alternative
      | _ => .null

def graft (schema part : Json) : List String → Json
  | [] => part
  | name :: rest =>
    let fields := known schema
    let inner := graft ((fields.lookup name).getD .null) part rest
    let update (key : String) (schema : Json) :=
      schema.setObjVal! key (Json.mkObj ((fields.filter (·.1 != name)) ++ [(name, inner)]))
    let schema := (object? schema).getD (Json.mkObj [("type", .str "object")])
    update "known" (if (Codegen.obj? schema "properties").isSome then update "properties" schema else schema)

open Codegen in
partial def record (name : String) (shape : Shape) (schema : Json) (path : String) : GenM Unit := do
  let described := known schema
  let names := described.map (·.1) ++ (if (obj? schema "properties").isSome then [] else
    (shape.fields.map (·.1)).filter fun field => !described.any (·.1 == field))
  let fields ← (names.mergeSort (· ≤ ·)).mapM fun field => do
    let inner := ((shape.fields.lookup field).getD .empty)
    let schema := (described.lookup field).getD .null
    return (field, schema, ← fieldType name field inner schema s!"{path}.{field}")
  let declarations := fields.map fun (field, schema, type) =>
    s!"{docComment "  " (str? schema "description")}  {identifier field} : Option {parenthesized type.type} := none\n"
  let renders := fields.map fun (field, _, type) =>
    let value := s!"value.{identifier field}"
    s!"optionalField {literal field} {if type.custom then s!"({value}.map fun value => {type.render "value"})" else value}"
  emit s!"{docComment "" (str? schema "description")}structure {name} where\n{String.join declarations}\ninstance : ToJson {name} where\n  toJson value := Json.mkObj ([\n    {",\n    ".intercalate renders}].filterMap id)\n"
where
  fieldType (owner field : String) (shape : Shape) (schema : Json) (path : String) : GenM FieldType := do
    let plain := field.map fun c => if c.isAlphanum then c else '-'
    let closed := !(properties schema).isEmpty
    let nested := !shape.opened && !(shape.fields.isEmpty && (known schema).isEmpty)
      && (schema == .null || str? schema "type" == some "object" && (obj? schema "additionalProperties").isNone)
    if closed || nested then
      let name ← freshName (owner ++ pascal plain)
      record name shape schema path
      return { type := name }
    Codegen.fieldType owner plain schema path

end Values

def Codegen.valuesModule (moduleName : String) (charts : List ChartSource) : Except String String := do
  let shape ← Reader.shapeOf charts
  let schema := charts.foldl (init := Json.null) fun schema chart =>
    if chart.schema == .null then schema else Values.graft schema (Values.normalize chart.schema [] chart.schema) chart.path
  let ((), state) := (Values.record "Values" shape schema "").run { names := ["Values"] }
  return s!"import Togepi\nopen Lean (Json ToJson toJson FromJson fromJson? JsonNumber)\nopen Togepi\n\nnamespace {moduleName}\n\n{"\n".intercalate state.declarations.toList}\ndef values (values : Values) : Json := toJson values\n\nend {moduleName}\n"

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

def yamlFile (path : System.FilePath) : IO Json := do
  unless ← path.pathExists do return .null
  return (← IO.ofExcept ((Yaml.parse (← IO.FS.readFile path)).mapError (IO.userError s!"{path}: {·}"))).headD .null

partial def readChart (directory : System.FilePath) (path : List String) : IO (List ChartSource) := do
  let relative (file : System.FilePath) := (file.toString.drop (directory.toString.length + 1)).toString
  let paths := (← directory.walkDir (enter := fun file => pure (file != directory / "charts"))).qsort (·.toString < ·.toString)
  let mut templates := []
  let mut files := []
  for file in paths do
    if ← file.isDir then continue
    let name := relative file
    let some text ← (some <$> IO.FS.readFile file) <|> pure none | continue
    if name.startsWith "templates/" then
      templates := templates ++ [← IO.ofExcept ((Template.parse text).mapError (IO.userError s!"{name}: {·}"))]
    else if (text.splitOn "{{").length > 1 then files := files ++ [(name, text)]
  let dependencies ← [directory / "Chart.yaml", directory / "requirements.yaml"].flatMapM fun file => do
    return ((← yamlFile file).getObjValAs? (List Json) "dependencies").toOption.getD []
  let switches := dependencies.flatMap fun dependency =>
    (((Codegen.str? dependency "condition").getD "").splitOn ",").filterMap (fun condition =>
      let condition := condition.trimAscii.toString
      if condition.isEmpty then none else some (path ++ condition.splitOn "."))
    ++ ((dependency.getObjValAs? (List String) "tags").toOption.getD []).map (["tags", ·])
  let schemaFile := directory / "values.schema.json"
  let schema ← if ← schemaFile.pathExists then
      IO.ofExcept ((Json.parse (← IO.FS.readFile schemaFile)).mapError (IO.userError s!"{schemaFile}: {·}"))
    else pure .null
  let chart : ChartSource := { path, templates, files, values := ← yamlFile (directory / "values.yaml"), schema, switches }
  let nested := directory / "charts"
  if ← nested.pathExists then
    for entry in ← nested.readDir do
      if entry.fileName.endsWith ".tgz" then
        let target := nested / s!"{entry.fileName}.unpacked"
        discard <| unpacked entry.path target
  let unpackedCharts ← if ← nested.pathExists then
      (← nested.readDir).toList.flatMapM fun entry =>
        if entry.fileName.endsWith ".unpacked" then chartDirectories entry.path else pure []
    else pure []
  let children ← ((← chartDirectories nested) ++ unpackedCharts).flatMapM fun child => do
    let some name := Codegen.str? (← yamlFile (child / "Chart.yaml")) "name" | return []
    let declared := dependencies.filter (Codegen.str? · "name" == some name)
    let names := if declared.isEmpty then [name] else declared.map fun dependency => (Codegen.str? dependency "alias").getD name
    names.flatMapM fun name => readChart child (path ++ [name])
  return chart :: children

def valuesSource (moduleName : String) (archive : System.FilePath) (cache : System.FilePath) : IO (Option String) := do
  let directory := cache / "charts" / archive.fileName.getD "chart"
  unless ← unpacked archive directory do return none
  let [chart] ← chartDirectories directory | return none
  try return some (← IO.ofExcept (Codegen.valuesModule moduleName (← readChart chart [])))
  catch error =>
    IO.eprintln s!"{moduleName}: its values aren't typed, because togepi can't read its templates: {error}"
    return some s!"import Togepi\nopen Lean (Json)\n\nnamespace {moduleName}\n\nabbrev Values := Json\n\ndef values (values : Values) : Json := values\n\nend {moduleName}\n"

end Togepi
