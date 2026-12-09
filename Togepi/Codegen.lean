module

public import Lean.Data.Json
public import Togepi.Core.Kind
public import Togepi.Core.Variables
public import Togepi.Core.Image

@[expose] public section

open Lean (Json)

namespace Togepi.Codegen

def keywords : List String :=
  [ "declare_command_config_elab_legacy", "declare_config_elab_legacy", "lemma", "register_linter_set", "reprove",
    "show_panel_widgets", "test_extern", "Prop", "Sort", "StateRefT", "Type", "_", "abbrev", "add_decl_doc", "ado", "assert_not_exists",
    "assert_not_imported", "at", "attribute", "aux_def", "axiom", "bif", "binder_predicate", "break",
    "builtin_cbv_simproc", "builtin_cbv_simproc_decl", "builtin_dsimproc", "builtin_dsimproc_decl",
    "builtin_grind_propagator", "builtin_initialize", "builtin_simproc", "builtin_simproc_decl", "by", "by_elab",
    "calc", "catch", "cbv_eval", "cbv_simproc", "cbv_simproc_decl", "class", "coinductive",
    "coinductive_fixpoint", "continue", "dbg_trace", "declare_bitwise_int_theorems",
    "declare_bitwise_uint_theorems", "declare_command_config_elab", "declare_config_elab",
    "declare_core_config_elab", "declare_decidable_int_quantifiers", "declare_decidable_uint_quantifiers",
    "declare_eval_bin", "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred", "declare_int_theorems",
    "declare_simp_like_tactic", "declare_sint_simprocs", "declare_syntax_cat", "declare_term_config_elab",
    "declare_uint_simprocs", "declare_uint_theorems", "decreasing_by", "def", "def_eval_config_item",
    "deprecated_module", "deprecated_syntax", "deriving", "do", "docs_to_verso", "dsimproc", "dsimproc_decl",
    "elab", "elab_rules", "elab_stx_quot", "else", "end", "eval_prec", "eval_prio", "example", "exists",
    "export", "extends", "finally", "for", "forall", "from", "fun", "generalizing", "grind_annotated",
    "grind_pattern", "grind_propagator", "have", "haveI", "hiding", "idbg", "if", "import", "in", "include",
    "include_str", "inductive", "inductive_fixpoint", "inferInstanceAs", "infix", "infixl", "infixr",
    "init_grind_norm", "init_quot", "initialize", "instance", "keysOf", "leading_parser", "let", "letI",
    "let_delayed", "let_expr", "let_fun", "let_tmp", "local", "logNamedError", "logNamedErrorAt",
    "logNamedWarning", "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr", "matches", "max_prec",
    "meta", "mod_cast", "monotonicity_by", "mut", "mutual", "namespace", "nat_lit", "no_index", "nofun",
    "nomatch", "noncomputable", "nonrec", "norm_cast_add_elim", "notation", "omit", "opaque", "open", "partial",
    "partial_fixpoint", "postfix", "prefix", "private", "protected", "public", "recall", "recommended_spelling",
    "register_builtin_option", "register_error_explanation", "register_grind_attr", "register_label_attr",
    "register_option", "register_parser_alias", "register_simp_attr", "register_sym_dsimp", "register_sym_simp",
    "register_sym_simp_attr", "register_tactic_tag", "renaming", "repeat", "return", "run_cmd", "run_elab",
    "run_meta", "scoped", "seal", "section", "set_library_suggestions", "set_option", "show", "show_term",
    "show_term_elab", "simproc", "simproc_decl", "sorry", "structure", "suffices", "syntax", "tactic_alt",
    "tactic_extension", "tactic_name", "tactic_tag", "termination_by", "then", "theorem", "this", "throwError",
    "throwErrorAt", "throwNamedError", "throwNamedErrorAt", "trailing_parser", "try", "unif_hint", "universe",
    "unless", "unlock_limits", "unsafe", "unseal", "until", "using", "variable", "where", "while", "with",
    "with_annotate_term", "with_weak_namespace", "without_expected_type", "λ" ]

def identifier (name : String) : String :=
  let chars := name.toList
  let plain := match chars with
    | c :: rest => (c.isAlpha || c == '_') && rest.all fun c => c.isAlphanum || c == '_' || c == '\''
    | [] => false
  if plain && !keywords.contains name then name else s!"«{name}»"

def pascal (text : String) : String :=
  let words := (text.splitOn "-").flatMap (·.splitOn "_") |>.flatMap (·.splitOn ".") |>.flatMap (·.splitOn " ")
  let joined := String.join (words.map String.capitalize)
  if (joined.toList.headD 'x').isDigit then "X" ++ joined else joined

def literal (text : String) : String :=
  let escape (c : Char) : String :=
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if c == '\r' then "\\r" else if c.toNat < 0x20 || c.toNat == 0x7f then
      let hex := Nat.toDigits 16 c.toNat
      "\\x" ++ String.ofList (List.replicate (2 - hex.length) '0' ++ hex)
    else c.toString
  "\"" ++ String.join (text.toList.map escape) ++ "\""

def docComment (indent : String) (description : Option String) : String :=
  match description with
  | none => ""
  | some text => s!"{indent}/-- {(text.replace "-/" "- /").replace "/-" "/ -"} -/\n"

def parenthesized (type : String) : String := if type.contains ' ' then s!"({type})" else type

def str? (schema : Json) (field : String) : Option String := (schema.getObjValAs? String field).toOption
def bool? (schema : Json) (field : String) : Bool := ((schema.getObjValAs? Bool field).toOption).getD false
def obj? (schema : Json) (field : String) : Option Json := (schema.getObjVal? field).toOption

def properties (schema : Json) : List (String × Json) :=
  match obj? schema "properties" with
  | some (.obj fields) => fields.toList
  | _ => []

def required (schema : Json) : List String := ((schema.getObjValAs? (List String) "required").toOption).getD []

structure FieldType where
  type : String
  render : String → String := (s!"toJson {·}")
  custom : Bool := false
  empty : Option String := none
  deriving Inhabited

structure State where
  declarations : Array String := #[]
  names : List String := []

abbrev GenM := StateM State

def freshName (base : String) : GenM String := do
  let names := (← get).names
  let name := if !names.contains base then base else
    let suffix := (List.range (names.length + 2)).find? (fun n => !names.contains s!"{base}{n + 2}") |>.getD 0
    s!"{base}{suffix + 2}"
  modify fun s => { s with names := name :: s.names }
  return name

def emit (declaration : String) : GenM Unit := modify fun s => { s with declarations := s.declarations.push declaration }

def enumType (name : String) (schema : Json) (values : List String) : GenM FieldType := do
  let name ← freshName name
  let constructors := values.map fun v => s!"  | {identifier v}\n"
  let cases := values.map fun v => s!"    | .{identifier v} => Json.str {literal v}\n"
  emit s!"{docComment "" (str? schema "description")}inductive {name} where\n{String.join constructors}\ninstance : ToJson {name} where\n  toJson\n{String.join cases}"
  return { type := name }

mutual

partial def fieldType (owner : String) (field : String) (schema : Json) (nested := false) : GenM FieldType := do
  if bool? schema "x-kubernetes-int-or-string" then return { type := "IntOrString" }
  match str? schema "type" with
  | some "string" =>
    match (schema.getObjValAs? (List String) "enum").toOption with
    | some values@(_ :: _) => enumType (owner ++ pascal field) schema values
    | _ => return { type := "String" }
  | some "integer" => return { type := "Int" }
  | some "number" => return { type := "JsonNumber" }
  | some "boolean" => return { type := "Bool" }
  | some "array" =>
    let items := (obj? schema "items").getD .null
    let keys := ((schema.getObjValAs? (List String) "x-kubernetes-list-map-keys").toOption).getD []
    let keyed := match keys with
      | [key] => if !nested && str? schema "x-kubernetes-list-type" == some "map"
          && (((properties items).lookup key).bind (str? · "type")) == some "string" then some key else none
      | _ => none
    match keyed with
    | some key =>
      let element ← structType (owner ++ pascal field) items [key]
      return { type := s!"KeyMap {parenthesized element}", render := (s!"{·}.toNamedList {literal key}"), custom := true, empty := some "{}" }
    | none =>
      let element ← fieldType owner field items (nested := true)
      return { type := s!"List {parenthesized element.type}", empty := some "[]" }
  | some "object" =>
    if !(properties schema).isEmpty then
      return { type := ← structType (owner ++ pascal field) schema [] }
    match obj? schema "additionalProperties" with
    | some values@(.obj _) =>
      let value ← fieldType owner field values (nested := true)
      return { type := s!"KeyMap {parenthesized value.type}", render := (s!"{·}.toJsonWith toJson"), custom := true, empty := some "{}" }
    | _ => return { type := "Json" }
  | _ => return { type := "Json" }

partial def structType (name : String) (schema : Json) (excluded : List String) : GenM String := do
  let name ← freshName name
  let fields ← (properties schema).filter (fun (f, _) => !excluded.contains f) |>.mapM fun (field, fieldSchema) => do
    let t ← fieldType name field fieldSchema
    return (field, fieldSchema, t)
  emit (structSource name "" (str? schema "description") fields (required schema))
  return name

partial def structSource (name parameter : String) (description : Option String) (fields : List (String × Json × FieldType))
    (requiredFields : List String) : String :=
  let declaration := fields.map fun (field, fieldSchema, t) =>
    let doc := docComment "  " (str? fieldSchema "description")
    if requiredFields.contains field then s!"{doc}  {identifier field} : {t.type}\n"
    else match t.empty with
      | some empty => s!"{doc}  {identifier field} : {t.type} := {empty}\n"
      | none => s!"{doc}  {identifier field} : Option {parenthesized t.type} := none\n"
  let renders := fields.map fun (field, _, t) =>
    let value := s!"value.{identifier field}"
    if requiredFields.contains field || t.empty.isSome || !t.custom then s!"({literal field}, {t.render value})"
    else s!"({literal field}, toJson ({value}.map fun value => {t.render "value"}))"
  let header := if parameter.isEmpty then s!"structure {name} where" else s!"structure {name} {parameter} where"
  let instanceHeader := if parameter.isEmpty then s!"instance : ToJson {name}" else s!"instance : ToJson ({name} scope)"
  s!"{docComment "" description}{header}\n{String.join declaration}\n{instanceHeader} where\n  toJson {if renders.isEmpty then "_" else "value"} := compactObject [{", ".intercalate renders}]\n"

end

def crdVersion (kind group scope : String) (version : Json) : Except String (String × String) := do
  let some name := str? version "name" | throw "CRD version without a name"
  let schema := ((obj? version "schema").bind (obj? · "openAPIV3Schema")).getD .null
  let namespaced := scope == "Namespaced"
  let top := (properties schema).filter fun (f, _) => !["apiVersion", "kind", "metadata", "status"].contains f
  let generate : GenM Unit := do
    let fields ← top.mapM fun (field, fieldSchema) => do return (field, fieldSchema, ← fieldType kind field fieldSchema)
    let parameter := if namespaced then "(scope : Namespace)" else "(scope : Unit)"
    emit (structSource kind parameter (str? schema "description") fields (required schema))
    emit s!"instance : Kind {kind} := ⟨⟨{literal group}, {literal name}, {literal kind}⟩⟩\n"
    let status := ((properties schema).lookup "status").getD .null
    if ((properties status).lookup "conditions").isSome then
      emit s!"instance (priority := low) : Readiness {kind} := ⟨some (.condition \"Ready\")⟩\n"
  let ((), state) := (generate.run { names := [kind] })
  return (pascal name, "\n".intercalate state.declarations.toList)

def crdModule (moduleName : String) (crd : Json) : Except String (String × String) := do
  let some spec := obj? crd "spec" | throw "CRD without spec"
  let some kind := (obj? spec "names").bind (str? · "kind") | throw "CRD without spec.names.kind"
  let some group := str? spec "group" | throw s!"{kind}: CRD without spec.group"
  let scope := (str? spec "scope").getD "Namespaced"
  let some (.arr versions) := obj? spec "versions" | throw s!"{kind}: CRD without versions"
  let served := versions.toList.filter fun v => ((v.getObjValAs? Bool "served").toOption).getD true
  let sections ← served.mapM fun version => do
    let (namespaceName, body) ← crdVersion kind group scope version
    let fullNamespace := s!"{moduleName}.{namespaceName}"
    return s!"namespace {fullNamespace}\n\n{body}\nend {fullNamespace}\n"
  let header := "import Togepi\nopen Lean (Json ToJson toJson JsonNumber)\nopen Togepi\n\n"
  return (kind, header ++ "\n".intercalate sections)

def gvk (object : Json) : Option GVK := do
  let apiVersion ← str? object "apiVersion"
  let kind ← str? object "kind"
  match apiVersion.splitOn "/" with
  | [version] => some ⟨"", version, kind⟩
  | [group, version] => some ⟨group, version, kind⟩
  | _ => none

def interpolated (text : String) (substitute : Bool) : String :=
  let ps := if substitute then placeholders text else []
  if ps.isEmpty then literal text else
  let template := ps.foldl (init := literal text) fun t p => t.replace (p.text : String) s!"\{vars.{identifier p.name}}"
  "s!" ++ template

def objectEntry (object : Json) (index : Nat) (substitute : Bool) : Except String String := do
  let some ⟨group, version, kind⟩ := gvk object | throw "object without apiVersion or kind"
  let metadata := (obj? object "metadata").getD .null
  let some name := str? metadata "name" | throw s!"{kind} without metadata.name"
  let ns := match str? metadata "namespace" with
    | some ns => s!"some {interpolated ns substitute}"
    | none => "none"
  return s!"    \{ id := ⟨⟨{literal group}, {literal version}, {literal kind}⟩, {interpolated name substitute}, {ns}⟩, json := documents.getD {index} .null }"

def releaseNamespace : String := "togepi-release-namespace"

def placed (text : String) : String :=
  match text.splitOn releaseNamespace with
  | [plain] => literal plain
  | ["", ""] => "ns"
  | parts => "(" ++ " ++ ns ++ ".intercalate (parts.map literal) ++ ")"

def releaseEntry (lookup : Bool) (object : Json) (index : Nat) : Except String String := do
  let some ⟨group, version, kind⟩ := gvk object | throw "object without apiVersion or kind"
  let metadata := (obj? object "metadata").getD .null
  let some name := str? metadata "name" | throw s!"{kind} without metadata.name"
  let ns := ((str? metadata "namespace").map (s!"some {placed ·}")).getD "none"
  return s!"    \{ id := ⟨⟨{literal group}, {literal version}, {literal kind}⟩, {placed name}, {ns}⟩, json := documents.getD {index} .null{if lookup then ", chart := some (chart ns)" else ""} }"

def versionDefinition : Option String → String
  | some version => s!"def version : String := {literal version}\n\n"
  | none => ""

def pinModule (moduleName version : String) (image : Option Image) : String :=
  let image := (image.map fun image =>
    s!"def image : Image := ⟨{literal image.repository}, {literal image.tag}, {literal image.digest}⟩\n\n").getD ""
  s!"import Togepi\nopen Togepi\n\nnamespace {moduleName}\n\n{versionDefinition (some version)}{image}end {moduleName}\n"

def releaseModule (moduleName : String) (objects : List Json) (lookup : Option (String × String × Json))
    (version : Option String := none) : Except String String := do
  let entries ← objects.zipIdx.mapM fun (object, index) => releaseEntry lookup.isSome object index
  let chart := match lookup with
    | some (archive, release, values) =>
      s!"def chart (ns : Namespace) : Chart :=\n  \{ archive := {literal archive}, release := {literal release}, releaseNamespace := ns\n    values := (Json.parse {literal values.compress}).toOption.getD .null }\n\n"
    | none => ""
  let json := (Json.arr objects.toArray).compress
  return s!"import Togepi\nopen Lean (Json)\nopen Togepi\n\nnamespace {moduleName}\n\n{versionDefinition version}def source : String := {literal json}\n\ndef placed (ns : Namespace) (text : String) : String := text.replace {literal releaseNamespace} ns\n\n{chart}def bundle (ns : Namespace) : Bundle :=\n  let documents := match Json.parse (placed ns source) with\n    | .ok (.arr documents) => documents.toList\n    | _ => []\n  ⟨[\n{",\n".intercalate entries}]⟩\n\ndef release : Namespaced Unit := fun ns => Builder.emit (bundle ns).objects\n\nend {moduleName}\n"

def bundleModule (moduleName : String) (text : String) (objects : List Json) (substitute : Bool)
    (version : Option String := none) : Except String String := do
  let entries ← objects.zipIdx.mapM fun (object, index) => objectEntry object index substitute
  let list := "[\n" ++ ",\n".intercalate entries ++ "]"
  if substitute then
    let ps := (placeholders text).foldl (init := []) fun acc p => if acc.any (·.name == p.name) then acc else acc ++ [p]
    let fields := ps.map fun p => match p.default with
      | some d => s!"  {identifier p.name} : String := {literal d}\n"
      | none => s!"  {identifier p.name} : String\n"
    let values := ", ".intercalate (ps.map fun p => s!"({literal p.name}, vars.{identifier p.name})")
    return s!"import Togepi\nimport Togepi.Core.YamlParse\nopen Lean (Json)\nopen Togepi\n\nnamespace {moduleName}\n\n{versionDefinition version}structure Variables where\n{String.join fields}\ndef source : String := {literal text}\n\ndef bundle (vars : Variables) : Bundle :=\n  let documents := (Yaml.parse (substituteVariables source [{values}])).toOption.getD []\n  ⟨{list}⟩\n\nend {moduleName}\n"
  else
    let json := (Json.arr objects.toArray).compress
    return s!"import Togepi\nopen Lean (Json)\nopen Togepi\n\nnamespace {moduleName}\n\n{versionDefinition version}def source : String := {literal json}\n\ndef bundle : Bundle :=\n  let documents := match Json.parse source with\n    | .ok (.arr documents) => documents.toList\n    | _ => []\n  ⟨{list}⟩\n\nend {moduleName}\n"

end Togepi.Codegen
