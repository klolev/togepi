module

public import Lean.Data.Json
public import Togepi.Core.Kind
public import Togepi.Core.Variables
public import Togepi.Core.Image
public import Togepi.Cel
public import Regex.Syntax.Parser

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

def keyedField (schema : Json) (nested : Bool) : Option String :=
  let items := (obj? schema "items").getD .null
  match ((schema.getObjValAs? (List String) "x-kubernetes-list-map-keys").toOption).getD [] with
  | [key] => if !nested && str? schema "x-kubernetes-list-type" == some "map"
      && (((properties items).lookup key).bind (str? · "type")) == some "string" then some key else none
  | _ => none

def emptyByDefault (schema : Json) : Bool :=
  !bool? schema "x-kubernetes-int-or-string" && (str? schema "type" == some "array" ||
    (str? schema "type" == some "object" && (properties schema).isEmpty && obj? schema "additionalProperties" matches some (.obj _)))

inductive CelType where
  | bool | int | string | duration | bytes
  | list (element : CelType)
  | map (value : CelType)
  | object (schema : Json)
  deriving Inhabited

def CelType.name : CelType → String
  | .bool => "bool" | .int => "int" | .string => "string" | .duration => "duration" | .bytes => "bytes"
  | .object _ => "object"
  | .list element => s!"list({element.name})" | .map value => s!"map({value.name})"

def CelType.scalar : CelType → Bool
  | .bool | .int | .string | .duration => true
  | _ => false

partial def celType (schema : Json) (nested := false) : Option (CelType × Option String) :=
  if bool? schema "x-kubernetes-int-or-string" then none else
  match str? schema "type" with
  | some "string" => some (.string, match (schema.getObjValAs? (List String) "enum").toOption with
      | some (_ :: _) => some "toString"
      | _ => none)
  | some "integer" => some (.int, none)
  | some "boolean" => some (.bool, none)
  | some "array" => do
    if (keyedField schema nested).isSome then none
    let (element, convert) ← celType ((obj? schema "items").getD .null) true
    return (.list element, convert.map fun f => s!"(·.map {f})")
  | some "object" =>
    if !(properties schema).isEmpty then some (.object schema, none) else do
    let some values@(.obj _) := obj? schema "additionalProperties" | none
    let (value, convert) ← celType values true
    return (.map value, convert.map fun f => s!"(·.filterMap fun value => some ({f} value))")
  | _ => none

structure FieldAccess where
  present : String → String
  value : String → String

def fieldAccess (field : String) (schema : Json) (isRequired : Bool) (convert : Option String) : FieldAccess :=
  let name := identifier field
  let converted (term : String) := match convert with
    | some f => s!"({term}.map {f})"
    | none => term
  if str? schema "type" == some "array" then
    let entries := if (keyedField schema false).isSome then ".entries" else ""
    { present := fun v => s!"!{v}.{name}{entries}.isEmpty", value := fun v => converted s!"(Cel.present {v}.{name})" }
  else if isRequired || emptyByDefault schema then
    { present := fun _ => "true", value := fun v => converted s!"(some {v}.{name})" }
  else { present := fun v => s!"{v}.{name}.isSome", value := fun v => converted s!"{v}.{name}" }

abbrev Variables := List (String × String × CelType)

partial def translate (variables : Variables) : Cel.Expr → Except String (String × CelType)
  | .int value => pure (s!"(some ({value} : Int))", .int)
  | .string value => pure (s!"(some {literal value})", .string)
  | .bool value => pure (s!"(some {value})", .bool)
  | .ident "oldSelf" => throw "it compares against the live object"
  | .select (.select (.ident "self") "metadata") "name" => match variables.lookup "metadata.name" with
    | some bound => pure bound
    | none => throw "only rules on the whole object can read metadata.name"
  | .ident name => match variables.lookup name with
    | some bound => pure bound
    | none => throw s!"unknown variable {name}"
  | .list elements => do
    let translated ← elements.mapM (translate variables)
    let some (_, type) := translated.head? | throw "empty list literals aren't supported"
    unless translated.all (·.2.name == type.name) do throw "mixed list literal"
    pure (s!"([{", ".intercalate (translated.map (·.1))}].mapM id)", .list type)
  | .select target field => do
    let (term, type) ← translate variables target
    match type with
    | .object schema =>
      let some fieldSchema := (properties schema).lookup field | throw s!"unknown field {field}"
      let some (fieldType, convert) := celType fieldSchema | throw s!"{field} has a type togepi can't check"
      let access := fieldAccess field fieldSchema ((required schema).contains field) convert
      pure (s!"({term}.bind fun parent => {access.value "parent"})", fieldType)
    | .map value => pure (s!"({term}.bind fun parent => parent.entries.lookup {literal field})", value)
    | _ => throw s!"can't select {field} from a {type.name}"
  | .call none "has" [.select target field] => do
    let (term, type) ← translate variables target
    match type with
    | .object schema =>
      let some fieldSchema := (properties schema).lookup field | throw s!"unknown field {field}"
      let access := fieldAccess field fieldSchema ((required schema).contains field) none
      let present := access.present "parent"
      pure (if present == "true" then s!"({term}.map fun _ => true)" else s!"({term}.map fun parent => {present})", .bool)
    | .map _ => pure (s!"({term}.map fun parent => parent.keys.contains {literal field})", .bool)
    | _ => throw s!"can't test {field} on a {type.name}"
  | .call none "size" [argument] | .call (some argument) "size" [] => do
    let (term, type) ← translate variables argument
    match type with
    | .string | .list _ => pure (s!"({term}.map fun value => (value.length : Int))", .int)
    | .bytes => pure (s!"({term}.map Cel.utf8Size)", .int)
    | .map _ => pure (s!"({term}.map fun value => (value.entries.length : Int))", .int)
    | _ => throw s!"can't take the size of a {type.name}"
  | .call none "duration" [argument] => do
    let (term, .string) ← translate variables argument | throw "duration needs a string"
    pure (s!"({term}.bind Cel.parseDuration)", .duration)
  | .call none "bytes" [argument] => do
    let (term, .string) ← translate variables argument | throw "bytes needs a string"
    pure (term, .bytes)
  | .call none "isIP" [argument] => do
    let (term, .string) ← translate variables argument | throw "isIP needs a string"
    pure (s!"({term}.map Cel.isIP)", .bool)
  | .call (some (.call (some (.call (some (.ident "format")) validator [])) "validate" [argument])) "hasValue" [] => do
    unless ["dns1123Label", "dns1123Subdomain", "dns1035Label", "qualifiedName", "labelValue"].contains validator do
      throw s!"format.{validator}() isn't supported yet"
    let (term, .string) ← translate variables argument | throw "validate needs a string"
    pure (s!"({term}.map fun text => !Cel.{validator} text)", .bool)
  | .call (some target) "sum" [] => do
    let (term, .list .int) ← translate variables target | throw "sum needs a list of integers"
    pure (s!"({term}.map List.sum)", .int)
  | .call (some target) "upperAscii" [] => do
    let (term, .string) ← translate variables target | throw "upperAscii needs a string"
    pure (s!"({term}.map Cel.upperAscii)", .string)
  | .call (some target) "lowerAscii" [] => do
    let (term, .string) ← translate variables target | throw "lowerAscii needs a string"
    pure (s!"({term}.map Cel.lowerAscii)", .string)
  | .call (some target) function [] => do
    let nanoseconds ← match function with
      | "getMilliseconds" => pure 1000000
      | "getSeconds" => pure 1000000000
      | "getMinutes" => pure 60000000000
      | "getHours" => pure 3600000000000
      | _ => throw s!"{function}() isn't supported yet"
    let (term, .duration) ← translate variables target | throw s!"{function} needs a duration"
    pure (s!"({term}.map (·.tdiv {nanoseconds}))", .int)
  | .call none "matches" [target, pattern] | .call (some target) "matches" [pattern] => do
    let (term, .string) ← translate variables target | throw "matches needs a string"
    let .string pattern := pattern | throw "matches needs a literal pattern"
    let .ok expression := Regex.Syntax.Parser.parse pattern | throw s!"togepi's regex parser can't read {pattern}"
    pure (s!"({term}.map (Cel.matchesRegex ({(toString (repr expression)).replace "\n" " "})))", .bool)
  | .call (some target) function [argument] => do
    unless ["startsWith", "endsWith", "contains"].contains function do throw s!"{function}() isn't supported yet"
    let (term, .string) ← translate variables target | throw s!"{function} needs a string"
    let (part, .string) ← translate variables argument | throw s!"{function} needs a string"
    pure (s!"(Cel.map2 Cel.{function} {term} {part})", .bool)
  | .call (some target) function [.ident name, body] => do
    unless ["all", "exists", "exists_one", "map", "filter"].contains function do throw s!"{function}() isn't supported yet"
    let (term, type) ← translate variables target
    let element := s!"element{variables.length}"
    let (values, elementType) ← match type with
      | .list elementType => pure ("collection", elementType)
      | .map _ => pure ("collection.keys", .string)
      | _ => throw s!"can't iterate over a {type.name}"
    let (bodyTerm, bodyType) ← translate ((name, s!"(some {element})", elementType) :: variables) body
    if function == "map" then
      return (s!"({term}.bind fun collection => {values}.mapM fun {element} => {bodyTerm})", .list bodyType)
    unless bodyType matches .bool do throw s!"{function} needs a boolean test"
    if function == "filter" then
      return (s!"({term}.bind fun collection => Cel.filter {values} fun {element} => {bodyTerm})", .list elementType)
    let combine := match function with | "all" => "all" | "exists" => "any" | _ => "existsOne"
    pure (s!"({term}.bind fun collection => Cel.{combine} {values} fun {element} => {bodyTerm})", .bool)
  | .call _ function _ => throw s!"{function}() isn't supported yet"
  | .index target key => do
    let (term, type) ← translate variables target
    let (keyTerm, keyType) ← translate variables key
    match type, keyType with
    | .list element, .int =>
      pure (s!"((Cel.map2 (fun values index => if index < 0 then none else values[index.toNat]?) {term} {keyTerm}).bind id)", element)
    | .map value, .string => pure (s!"((Cel.map2 (fun values key => values.entries.lookup key) {term} {keyTerm}).bind id)", value)
    | _, _ => throw s!"can't index a {type.name} with a {keyType.name}"
  | .unary "!" operand => do
    let (term, .bool) ← translate variables operand | throw "! needs a boolean"
    pure (s!"({term}.map (!·))", .bool)
  | .unary _ operand => do
    let (term, .int) ← translate variables operand | throw "- needs an integer"
    pure (s!"({term}.map fun value => -value)", .int)
  | .binary operator left right => do
    let (first, firstType) ← translate variables left
    let (second, secondType) ← translate variables right
    let same := firstType.name == secondType.name
    let lift (function : String) (type : CelType) := pure (s!"(Cel.map2 {function} {first} {second})", type)
    match operator, firstType, secondType with
    | "&&", .bool, .bool => pure (s!"(Cel.and {first} {second})", .bool)
    | "||", .bool, .bool => pure (s!"(Cel.or {first} {second})", .bool)
    | "in", _, .list element =>
      if firstType.scalar && element.name == firstType.name then lift "(fun element elements => elements.contains element)" .bool
      else throw "unsupported in"
    | "in", .string, .map _ => lift "(fun key elements => elements.keys.contains key)" .bool
    | "==", _, _ | "!=", _, _ =>
      if firstType.scalar && same then lift s!"(· {operator} ·)" .bool else throw s!"can't compare a {firstType.name} with {operator}"
    | "<", _, _ | "<=", _, _ | ">", _, _ | ">=", _, _ =>
      if same && ["int", "string", "duration"].contains firstType.name then lift s!"(fun first second => decide (first {operator} second))" .bool
      else throw s!"can't order a {firstType.name}"
    | "+", .int, .int | "-", .int, .int | "*", .int, .int => lift s!"(· {operator} ·)" .int
    | "/", .int, .int => pure (s!"(Cel.divide {first} {second})", .int)
    | "%", .int, .int => pure (s!"(Cel.remainder {first} {second})", .int)
    | "+", .string, .string => lift "(· ++ ·)" .string
    | "+", .list _, .list _ => if same then lift "(· ++ ·)" firstType else throw "mixed list concatenation"
    | _, _, _ => throw s!"{operator} on a {firstType.name} isn't supported"
  | .conditional test yes no => do
    let (testTerm, .bool) ← translate variables test | throw "the condition isn't a boolean"
    let (yesTerm, type) ← translate variables yes
    let (noTerm, noType) ← translate variables no
    unless type.name == noType.name do throw "the branches have different types"
    pure (s!"({testTerm}.bind fun test => if test then {yesTerm} else {noTerm})", type)

structure FieldType where
  type : String
  render : String → String := (s!"toJson {·}")
  custom : Bool := false
  empty : Option String := none
  violations : Option (String → String) := none
  deriving Inhabited

structure CelReport where
  checked : Nat := 0
  transitions : Nat := 0
  skipped : List String := []

structure State where
  declarations : Array String := #[]
  names : List String := []
  report : CelReport := {}

abbrev GenM := StateM State

def freshName (base : String) : GenM String := do
  let names := (← get).names
  let name := if !names.contains base then base else
    let suffix := (List.range (names.length + 2)).find? (fun n => !names.contains s!"{base}{n + 2}") |>.getD 0
    s!"{base}{suffix + 2}"
  modify fun s => { s with names := name :: s.names }
  return name

def skip (path : String) (rule : String) (reason : String) : GenM Unit :=
  let location := if path.isEmpty then "" else s!"{path}: "
  modify fun s => { s with report.skipped := s.report.skipped ++ [s!"{location}{rule} ({reason})"] }

def rules (schema : Json) : List Json :=
  match obj? schema "x-kubernetes-validations" with
  | some (.arr rules) => rules.toList
  | _ => []

def isStruct (schema : Json) : Bool := str? schema "type" == some "object" && !(properties schema).isEmpty

def withoutProperties (schema : Json) (excluded : List String) : Json :=
  schema.setObjVal! "properties" (Json.mkObj ((properties schema).filter fun (f, _) => !excluded.contains f))

def checks (path : String) (schema : Json) (self : Option (String × CelType)) (variables : Variables := []) :
    GenM (List String) :=
  (rules schema).filterMapM fun rule => do
    let text := (str? rule "rule").getD ""
    if (text.splitOn "oldSelf").length > 1 then
      modify fun s => { s with report.transitions := s.report.transitions + 1 }
      return none
    let message := (str? rule "message").getD s!"failed rule: {text}"
    let check : Except String String := do
      let some (self, type) := self | throw "the field has a type togepi can't check"
      let (term, .bool) ← translate (("self", self, type) :: variables) (← Cel.parse text) | throw "the rule isn't a boolean"
      pure s!"(Cel.check {term} {literal (if path.isEmpty then message else s!"{path}: {message}")})"
    match check with
    | .ok check =>
      modify fun s => { s with report.checked := s.report.checked + 1 }
      return some check
    | .error reason => skip path text reason; return none

def selfChecks (path : String) (schema : Json) (bound : String) (variables : Variables := []) : GenM (List String) :=
  checks path schema (variables := variables) <| (celType schema).map fun (type, convert) =>
    (match convert with
      | some f => s!"((some {bound}).map {f})"
      | none => s!"(some {bound})", type)

def ruleChecks (path field : String) (schema : Json) (isRequired : Bool) : GenM (List String) := do
  if isStruct schema then return []
  let access (convert : Option String) := fieldAccess field schema isRequired convert
  let present := (access none).present "value"
  let found ← checks path schema ((celType schema).map fun (type, convert) => ((access convert).value "value", type))
  return found.map fun check => if present == "true" then check else s!"(if {present} then {check} else [])"

def violationTerms (path : String) (fields : List (String × Json × FieldType)) (requiredFields : List String) :
    GenM (List String) := do
  let mut terms := []
  for (field, fieldSchema, type) in fields do
    let fieldPath := if path.isEmpty then field else s!"{path}.{field}"
    terms := terms ++ (← ruleChecks fieldPath field fieldSchema (requiredFields.contains field))
    if let some violations := type.violations then
      let term := s!"value.{identifier field}"
      terms := terms ++ [if requiredFields.contains field || type.empty.isSome then violations term
        else s!"({term}.map fun element => {violations "element"}).getD []"]
  return terms

def emit (declaration : String) : GenM Unit := modify fun s => { s with declarations := s.declarations.push declaration }

def enumType (name : String) (schema : Json) (values : List String) : GenM FieldType := do
  let name ← freshName name
  let constructors := values.map fun v => s!"  | {identifier v}\n"
  let cases := values.map fun v => s!"    | .{identifier v} => Json.str {literal v}\n"
  let names := values.map fun v => s!"    | .{identifier v} => {literal v}\n"
  emit s!"{docComment "" (str? schema "description")}inductive {name} where\n{String.join constructors}\ninstance : ToJson {name} where\n  toJson\n{String.join cases}\ninstance : ToString {name} where\n  toString\n{String.join names}"
  return { type := name }

mutual

partial def fieldType (owner : String) (field : String) (schema : Json) (path : String) (nested := false) : GenM FieldType := do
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
    match keyedField schema nested with
    | some key =>
      let (element, checked) ← structType (owner ++ pascal field) items [key] path
      return { type := s!"KeyMap {parenthesized element}", render := (s!"{·}.toNamedList {literal key}"), custom := true
               empty := some "{}"
               violations := if checked then some (s!"({·}.entries.flatMap fun (_, element) => {element}.violations element)") else none }
    | none =>
      let element ← fieldType owner field items path (nested := true)
      let elementChecks := (← if isStruct items then pure [] else selfChecks path items "element")
        ++ (element.violations.map (· "element")).toList
      return { type := s!"List {parenthesized element.type}", empty := some "[]"
               violations := if elementChecks.isEmpty then none else
                 some fun v => s!"({v}.flatMap fun element => {" ++ ".intercalate elementChecks})" }
  | some "object" =>
    if !(properties schema).isEmpty then
      let (name, checked) ← structType (owner ++ pascal field) schema [] path
      return { type := name, violations := if checked then some (s!"({name}.violations {·})") else none }
    match obj? schema "additionalProperties" with
    | some values@(.obj _) =>
      let value ← fieldType owner field values path (nested := true)
      let valueChecks := (← if isStruct values then pure [] else selfChecks path values "element")
        ++ (value.violations.map (· "element")).toList
      return { type := s!"KeyMap {parenthesized value.type}", render := (s!"{·}.toJsonWith toJson"), custom := true, empty := some "{}"
               violations := if valueChecks.isEmpty then none else
                 some fun v => s!"({v}.entries.flatMap fun (_, element) => {" ++ ".intercalate valueChecks})" }
    | _ => return { type := "Json" }
  | _ => return { type := "Json" }

partial def structType (name : String) (schema : Json) (excluded : List String) (path : String) : GenM (String × Bool) := do
  let name ← freshName name
  let fields ← (properties schema).filter (fun (f, _) => !excluded.contains f) |>.mapM fun (field, fieldSchema) => do
    let t ← fieldType name field fieldSchema s!"{path}.{field}"
    return (field, fieldSchema, t)
  emit (structSource name "" (str? schema "description") fields (required schema))
  let found := (← selfChecks path (withoutProperties schema excluded) "value") ++ (← violationTerms path fields (required schema))
  if found.isEmpty then return (name, false)
  emit s!"def {name}.violations (value : {name}) : List String :=\n  {" ++\n    ".intercalate found}\n"
  return (name, true)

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

def crdVersion (kind group scope : String) (version : Json) : Except String (String × String × CelReport) := do
  let some name := str? version "name" | throw "CRD version without a name"
  let schema := ((obj? version "schema").bind (obj? · "openAPIV3Schema")).getD .null
  let namespaced := scope == "Namespaced"
  let top := (properties schema).filter fun (f, _) => !["apiVersion", "kind", "metadata", "status"].contains f
  let generate : GenM Unit := do
    let fields ← top.mapM fun (field, fieldSchema) => do return (field, fieldSchema, ← fieldType kind field fieldSchema field)
    let parameter := if namespaced then "(scope : Namespace)" else "(scope : Unit)"
    emit (structSource kind parameter (str? schema "description") fields (required schema))
    let own ← selfChecks "" (withoutProperties schema ["apiVersion", "kind", "metadata", "status"]) "value"
      [("metadata.name", "(some _name)", .string)]
    let found := own ++ (← violationTerms "" fields (required schema))
    unless found.isEmpty do
      emit s!"instance : Validations {kind} := ⟨fun _name value =>\n  {" ++\n    ".intercalate found}⟩\n"
    emit s!"instance : Kind {kind} := ⟨⟨{literal group}, {literal name}, {literal kind}⟩⟩\n"
    let status := ((properties schema).lookup "status").getD .null
    if ((properties status).lookup "conditions").isSome then
      emit s!"instance (priority := low) : Readiness {kind} := ⟨some (.condition \"Ready\")⟩\n"
  let ((), state) := (generate.run { names := [kind] })
  return (pascal name, "\n".intercalate state.declarations.toList, state.report)

def crdModule (moduleName : String) (crd : Json) : Except String (String × String × CelReport) := do
  let some spec := obj? crd "spec" | throw "CRD without spec"
  let some kind := (obj? spec "names").bind (str? · "kind") | throw "CRD without spec.names.kind"
  let some group := str? spec "group" | throw s!"{kind}: CRD without spec.group"
  let scope := (str? spec "scope").getD "Namespaced"
  let some (.arr versions) := obj? spec "versions" | throw s!"{kind}: CRD without versions"
  let served := versions.toList.filter fun v => ((v.getObjValAs? Bool "served").toOption).getD true
  let sections ← served.mapM fun version => do
    let (namespaceName, body, report) ← crdVersion kind group scope version
    let fullNamespace := s!"{moduleName}.{namespaceName}"
    return (s!"namespace {fullNamespace}\n\n{body}\nend {fullNamespace}\n",
      { report with skipped := report.skipped.map (s!"{kind} {namespaceName} {·}") })
  let header := "import Togepi\nopen Lean (Json ToJson toJson JsonNumber)\nopen Togepi\n\n"
  let report := sections.foldl (fun (total : CelReport) (_, report) =>
    { checked := total.checked + report.checked, transitions := total.transitions + report.transitions
      skipped := total.skipped ++ report.skipped }) {}
  return (kind, header ++ "\n".intercalate (sections.map (·.1)), report)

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
