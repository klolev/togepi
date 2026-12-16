module

public import Togepi.Helm.Text
public import Togepi.Helm.Yaml
public import Togepi.Helm.ReadYaml

@[expose] public section

open Lean (Json JsonNumber)

namespace Togepi.Helm

open Template (Expression Node)

def normalized (value : JsonNumber) : JsonNumber :=
  let (digits, point) := digitsOf value
  let mantissa : Int := digits.toNat!
  let signed := if value.mantissa < 0 then -mantissa else mantissa
  let exponent := (digits.length : Int) - point
  if exponent ≥ 0 then ⟨signed, exponent.toNat⟩ else ⟨signed * 10 ^ (-exponent).toNat, 0⟩

def scaled (value : JsonNumber) (exponent : Nat) : Int := value.mantissa * 10 ^ (exponent - value.exponent)

def lessThan (first second : JsonNumber) : Bool :=
  let exponent := max first.exponent second.exponent
  scaled first exponent < scaled second exponent

def number? (text : String) : Option JsonNumber :=
  match Togepi.Yaml.float? text with
  | some (.num value) => some value
  | _ => none

def toInteger : Value → Int
  | .integer value => value
  | .float value => truncated value
  | .bool value => if value then 1 else 0
  | .text text => ((Togepi.Yaml.integer? text) <|> ((number? text).filter fun value =>
      scaled value value.exponent % (10 ^ value.exponent : Nat) == 0).map truncated).getD 0
  | _ => 0

def toNumber : Value → JsonNumber
  | .integer value => value
  | .float value => value
  | .bool value => if value then 1 else 0
  | .text text => (number? text).getD 0
  | _ => 0

def divided (first second : JsonNumber) : Except String JsonNumber :=
  if second.mantissa == 0 then throw "division by 0" else
  let numerator := first.mantissa * 10 ^ (second.exponent + 16)
  let denominator := second.mantissa * 10 ^ first.exponent
  let quotient := (2 * numerator.natAbs + denominator.natAbs) / (2 * denominator.natAbs)
  pure (normalized ⟨if (numerator < 0) != (denominator < 0) then -quotient else quotient, 16⟩)

def rounded (value : JsonNumber) (places : Nat) (up : Nat → Nat → Bool) : JsonNumber :=
  if value.exponent ≤ places then value else
  let unit := 10 ^ (value.exponent - places)
  let quotient := value.mantissa.natAbs / unit
  let quotient := if up (value.mantissa.natAbs % unit) unit then quotient + 1 else quotient
  normalized ⟨if value.mantissa < 0 then -quotient else quotient, places⟩

def getVariable (name : String) : RenderM Value := do
  let some value := (← get).variables.lookup name | throw s!"undefined variable ${name}"
  return value

def declare (name : String) (value : Value) : RenderM Unit :=
  modify fun s => { s with variables := (name, value) :: s.variables }

def assign (name : String) (value : Value) : RenderM Unit :=
  modify fun s => { s with variables := replace s.variables }
where
  replace : List (String × Value) → List (String × Value)
    | (current, old) :: rest => if current == name then (name, value) :: rest else (current, old) :: replace rest
    | [] => []

def within (action : RenderM α) : RenderM α := do
  let variables := (← get).variables.length
  let result ← action
  modify fun s => { s with variables := s.variables.drop (s.variables.length - variables) }
  return result

def write (text : String) : RenderM Unit := modify fun s => { s with output := s.output ++ text }

def captured (action : RenderM Unit) : RenderM String := do
  let before := (← get).output
  modify fun s => { s with output := "" }
  action
  modifyGet fun s => (s.output, { s with output := before })

def itemsOf : Value → RenderM (Array Value)
  | .list items => pure items
  | .null => pure #[]
  | .apis => return ((← read).apiVersions.map .text).toArray
  | value => throw s!"expected a list, not a {value.type}"

def asText : Value → RenderM String
  | .text text => pure text
  | value => throw s!"expected a string, not a {value.type}"

def strings (value : Value) : RenderM (List String) := do
  match value with
  | .list items => (items.toList.filter (!· matches .null)).mapM printed
  | .null => return []
  | value => return [← printed value]

def dictionary (value : Value) : RenderM Nat := do
  match value with
  | .map reference => return reference
  | .null => modifyGet fun s => (s.heap.size, { s with heap := s.heap.push {} })
  | value => throw s!"expected a map, not a {value.type}"

def object (entries : List (String × Value)) : RenderM Value := allocate (.ofList entries)

def emptyValue : Value → RenderM Bool
  | .map reference => return (← fieldsOf reference).isEmpty
  | value => isEmpty value

partial def merge (overwrite : Bool) (target source : Nat) : RenderM Unit := do
  for (key, value) in (← fieldsOf source).toList do
    let existing := (← fieldsOf target).get? key
    match existing, value with
    | some (.map inner), .map other => merge overwrite inner other
    | _, .null => if overwrite || existing.isNone then updateFields target (·.insert key value)
    | some (.list items), .list others =>
      if !others.isEmpty && (overwrite || items.isEmpty) then updateFields target (·.insert key value)
    | some old, _ => if overwrite || (← emptyValue old) then updateFields target (·.insert key value)
    | none, _ => updateFields target (·.insert key value)

def select (value : Value) (name : String) : RenderM Value := do
  match value with
  | .map reference => return ((← fieldsOf reference).get? name).getD (if name == "AsMap" then value else .null)
  | .null => throw s!"nil pointer evaluating interface \{}.{name}"
  | .files entries => match name with
    | "AsConfig" => return .text (Yaml.document (Json.mkObj (entries.map fun (path, text) => (baseName path, .str text)))).trimAsciiEnd.toString
    | "AsSecrets" => return .text (Yaml.document (Json.mkObj (entries.map fun (path, text) =>
        (baseName path, .str (base64 text.toUTF8))))).trimAsciiEnd.toString
    | _ => throw s!"can't evaluate field {name} in files"
  | value => throw s!"can't evaluate field {name} in type {value.type}"

def comparable : Value → RenderM Value
  | .map _ | .list _ | .files _ | .apis => throw "non-comparable types"
  | value => pure value

def same (first second : Value) : RenderM Bool := do
  match first, second with
  | .null, .null => return true
  | .null, _ | _, .null => return false
  | .bool a, .bool b => return a == b
  | .integer a, .integer b => return a == b
  | .float a, .float b => return !lessThan a b && !lessThan b a
  | .text a, .text b => return a == b
  | first, second => throw s!"incompatible types for comparison: {first.type} and {second.type}"

def less (first second : Value) : RenderM Bool := do
  match first, second with
  | .integer a, .integer b => return a < b
  | .float a, .float b => return lessThan a b
  | .text a, .text b => return a < b
  | first, second => throw s!"incompatible types for comparison: {first.type} and {second.type}"

def placeholder : Value := .text generatedValue

def binaryMark : String := "binary:" ++ (Char.ofNat 0).toString

def generators : List String :=
  ["randAlphaNum", "randAlpha", "randNumeric", "randAscii", "randBytes", "randInt", "uuidv4", "genPrivateKey", "htpasswd", "bcrypt",
   "derivePassword", "encryptAES", "now", "date", "dateInZone", "date_in_zone",
   "htmlDate", "ago", "unixEpoch", "shuffle"]

def certificates : List String :=
  ["genCA", "genCAWithKey", "genSelfSignedCert", "genSelfSignedCertWithKey", "genSignedCert", "genSignedCertWithKey", "buildCustomCert"]

def transforming : List String :=
  ["b64enc", "b64dec", "sha256sum", "sha1sum", "sha512sum", "adler32sum", "trunc", "substr", "upper", "lower", "title", "nospace",
   "replace", "trimSuffix", "trimPrefix", "trimAll"]

def duration? (text : String) : Option Nat :=
  let unsigned := match text.toList with
    | '-' :: rest | '+' :: rest => rest
    | rest => rest
  if unsigned == ['0'] then some 0 else if unsigned.isEmpty then none else go unsigned unsigned.length 0
where
  go (text : List Char) (fuel total : Nat) : Option Nat :=
    match fuel, text with
    | _, [] => some total
    | 0, _ => none
    | fuel + 1, text =>
      let amount := text.takeWhile fun c => c.isDigit || c == '.'
      let rest := text.drop amount.length
      let unit := String.ofList (rest.takeWhile fun c => !c.isDigit && c != '.')
      let digits := amount.filter (· != '.')
      if digits.isEmpty || amount.length > digits.length + 1 || !["ns", "us", "µs", "μs", "ms", "s", "m", "h"].contains unit then none
      else go (rest.drop unit.length) fuel (total + (String.ofList digits).toNat!)

def slice (items : Array Value) (start stop : Int) : Array Value := items.extract start.toNat stop.toNat

def trimmedSet (characters text : String) : String :=
  let drop (text : List Char) := text.dropWhile (characters.contains ·)
  String.ofList (drop (drop text.toList).reverse).reverse

partial def steps (start stop step : Int) : List Value :=
  if step == 0 || (step > 0 && start ≥ stop) || (step < 0 && start ≤ stop) then [] else .integer start :: steps (start + step) stop step

def pick (value : Value) : RenderM String := do
  match value with
  | .text _ | .bool _ | .integer _ | .float _ | .null => printed value
  | value => throw s!"expected a string, not a {value.type}"

def textFunction : String → List Value → RenderM (Option Value)
  | name, arguments => do
    let text (value : RenderM String) : RenderM (Option Value) := return some (.text (← value))
    let truth (value : Bool) : RenderM (Option Value) := pure (some (.bool value))
    match name, arguments with
    | "toString", [value] => text (printed value)
    | "trim", [value] => text (return (← asText value).trimAscii.toString)
    | "trimAll", [set, value] => text (return trimmedSet (← asText set) (← asText value))
    | "trimSuffix", [suffix, value] => text do
      let (suffix, value) := (← asText suffix, ← asText value)
      return if !suffix.isEmpty && value.endsWith suffix then (value.take (value.length - suffix.length)).toString else value
    | "trimPrefix", [start, value] => text do
      let (start, value) := (← asText start, ← asText value)
      return if value.startsWith start then (value.drop start.length).toString else value
    | "upper", [value] => text (return (← asText value).toUpper)
    | "lower", [value] => text (return (← asText value).toLower)
    | "title", [value] => text (return titled (← asText value))
    | "untitle", [value] => text do
      let value ← asText value
      return (value.take 1).toString.toLower ++ (value.drop 1).toString
    | "repeat", [count, value] => text (return String.join (List.replicate (toInteger count).toNat (← asText value)))
    | "substr", [start, stop, value] => text do
      let value ← asText value
      let (start, stop) := (toInteger start, toInteger stop)
      let stop := if stop < 0 || stop > value.length then (value.length : Int) else stop
      return ((value.take stop.toNat).drop (max start 0).toNat).toString
    | "trunc", [count, value] => text do
      let value ← asText value
      let count := toInteger count
      return if count < 0 && value.length + count > 0 then (value.drop (value.length + count).toNat).toString
        else if count ≥ 0 then (value.take count.toNat).toString else value
    | "nospace", [value] => text (return String.ofList ((← asText value).toList.filter (!·.isWhitespace)))
    | "contains", [part, value] => truth ((← asText value).contains (← asText part))
    | "hasPrefix", [part, value] => truth ((← asText value).startsWith (← asText part))
    | "hasSuffix", [part, value] => truth ((← asText value).endsWith (← asText part))
    | "quote", values => text do
      return " ".intercalate (← (values.filter (!· matches .null)).mapM fun value => return quotedText (← printed value))
    | "squote", values => text do
      return " ".intercalate (← (values.filter (!· matches .null)).mapM fun value => return s!"'{← printed value}'")
    | "cat", values => text (return " ".intercalate (← (values.filter (!· matches .null)).mapM printed))
    | "indent", [count, value] => text (return indented (toInteger count).toNat (← asText value))
    | "nindent", [count, value] => text (return "\n" ++ indented (toInteger count).toNat (← asText value))
    | "replace", [old, new, value] => text do
      let old ← asText old
      let value ← asText value
      let new ← asText new
      return if old.isEmpty then value else value.replace old new
    | "join", [separator, value] => text (return (← asText separator).intercalate (← strings value))
    | "splitList", [separator, value] => return some (.list (((← asText value).splitOn (← asText separator)).map .text).toArray)
    | "split", [separator, value] =>
      return some (← object (((← asText value).splitOn (← asText separator)).zipIdx.map fun (part, index) => (s!"_{index}", .text part)))
    | "splitn", [separator, count, value] => do
      let separator ← asText separator
      let parts := (← asText value).splitOn separator
      let count := (toInteger count).toNat
      let parts := if parts.length ≤ count then parts else parts.take (count - 1) ++ [separator.intercalate (parts.drop (count - 1))]
      return some (← object (parts.zipIdx.map fun (part, index) => (s!"_{index}", .text part)))
    | "b64enc", [value] => text do
      let value ← asText value
      return if value.startsWith binaryMark then (value.drop binaryMark.length).toString else base64 value.toUTF8
    | "b64dec", [value] => text do
      return ((base64Decode (← asText value)).bind String.fromUTF8?).getD "illegal base64 data"
    | "sha256sum", [value] => text (return sha256 (← asText value))
    | "sha1sum", [value] => text (return sha1 (← asText value))
    | "base", [value] | "osBase", [value] => text (return baseName (← asText value))
    | "dir", [value] | "osDir", [value] => text (return directoryName (← asText value))
    | "clean", [value] | "osClean", [value] => text (return cleaned (← asText value))
    | "ext", [value] | "osExt", [value] => text (return extension (← asText value))
    | "regexMatch", [pattern, value] | "mustRegexMatch", [pattern, value] => do truth (← matchesText (← asText pattern) (← asText value))
    | "regexFind", [pattern, value] | "mustRegexFind", [pattern, value] =>
      text (return ((← compiled (← asText pattern)).extract (← asText value)).getD "")
    | "regexFindAll", [pattern, value, count] | "mustRegexFindAll", [pattern, value, count] => do
      let found := ((← compiled (← asText pattern)).extractAll (← asText value)).map Value.text
      return some (.list (if toInteger count < 0 then found else found.take (toInteger count).toNat))
    | "regexReplaceAll", [pattern, value, new] | "mustRegexReplaceAll", [pattern, value, new] => text do
      let new ← asText new
      return (← compiled (← asText pattern)).transformAll (← asText value) (expanded new)
    | "regexReplaceAllLiteral", [pattern, value, new] | "mustRegexReplaceAllLiteral", [pattern, value, new] => text do
      let new ← asText new
      return (← compiled (← asText pattern)).transformAll (← asText value) fun _ => new
    | "regexSplit", [pattern, value, count] | "mustRegexSplit", [pattern, value, count] => do
      let parts := ((← compiled (← asText pattern)).split (← asText value)).map (·.toString)
      if toInteger count ≥ 0 && toInteger count < parts.size then throw "regexSplit with a limit isn't supported by togepi yet"
      return some (.list (parts.map .text))
    | "regexQuoteMeta", [value] => text (return quotedPattern (← asText value))
    | "semverCompare", [constraint, version] => truth (← satisfies (← asText constraint) (← asText version))
    | "semver", [version] => do
      let parsed ← semver (← asText version)
      return some (← object [("Major", .integer parsed.major), ("Minor", .integer parsed.minor), ("Patch", .integer parsed.patch),
        ("Prerelease", .text (".".intercalate parsed.prerelease)), ("Original", version),
        ("Metadata", .text ("+".intercalate (((← asText version).splitOn "+").drop 1)))])
    | "printf", .text template :: arguments => text (format template arguments)
    | "print", arguments => text (sprint arguments)
    | "println", arguments => text (return " ".intercalate (← arguments.mapM printed) ++ "\n")
    | "urlquery", [value] => text do
      return String.join ((← printed value).toUTF8.toList.map fun byte =>
        let c := Char.ofNat byte.toNat
        if c.isAlphanum || "-_.~".contains c then c.toString else if c == ' ' then "+" else "%" ++ hexadecimal byte.toNat 2 true)
    | _, _ => return none
where
  indented (count : Nat) (text : String) : String :=
    let margin := "".pushn ' ' count
    margin ++ text.replace "\n" ("\n" ++ margin)
  sprint : List Value → RenderM String
    | [] => return ""
    | [value] => printed value
    | first :: second :: rest => do
      let space := if first matches .text _ || second matches .text _ then "" else " "
      return (← printed first) ++ space ++ (← sprint (second :: rest))

def numberFunction : String → List Value → Except String (Option Value)
  | name, arguments => do
    let integer (value : Int) : Except String (Option Value) := pure (some (.integer value))
    let float (value : JsonNumber) : Except String (Option Value) := pure (some (.float (normalized value)))
    let folded (values : List Value) (operation : JsonNumber → JsonNumber → Except String JsonNumber) := do
      let first :: rest := values.map toNumber | throw s!"{name} needs arguments"
      float (← rest.foldlM operation first)
    match name, arguments with
    | "int", [value] | "int64", [value] => integer (toInteger value)
    | "float64", [value] => float (toNumber value)
    | "atoi", [.text value] => integer (((value.toInt?).getD 0))
    | "add", values => integer ((values.map toInteger).foldl (· + ·) 0)
    | "add1", [value] => integer (toInteger value + 1)
    | "sub", [first, second] => integer (toInteger first - toInteger second)
    | "mul", first :: values => integer ((values.map toInteger).foldl (· * ·) (toInteger first))
    | "div", [first, second] => if toInteger second == 0 then throw "integer divide by zero" else integer ((toInteger first).tdiv (toInteger second))
    | "mod", [first, second] => if toInteger second == 0 then throw "integer divide by zero" else integer ((toInteger first).tmod (toInteger second))
    | "max", first :: values | "biggest", first :: values => integer ((values.map toInteger).foldl max (toInteger first))
    | "min", first :: values => integer ((values.map toInteger).foldl min (toInteger first))
    | "maxf", first :: values => float ((values.map toNumber).foldl (fun a b => if lessThan a b then b else a) (toNumber first))
    | "minf", first :: values => float ((values.map toNumber).foldl (fun a b => if lessThan b a then b else a) (toNumber first))
    | "addf", values => folded values fun a b => pure ⟨scaled a (max a.exponent b.exponent) + scaled b (max a.exponent b.exponent), max a.exponent b.exponent⟩
    | "subf", values => folded values fun a b => pure ⟨scaled a (max a.exponent b.exponent) - scaled b (max a.exponent b.exponent), max a.exponent b.exponent⟩
    | "mulf", values => folded values fun a b => pure ⟨a.mantissa * b.mantissa, a.exponent + b.exponent⟩
    | "divf", values => folded values divided
    | "floor", [value] => let value := toNumber value; float (rounded value 0 fun rest _ => value.mantissa < 0 && rest > 0)
    | "ceil", [value] => let value := toNumber value; float (rounded value 0 fun rest _ => value.mantissa > 0 && rest > 0)
    | "round", value :: places :: _ => float (rounded (toNumber value) (toInteger places).toNat fun rest unit => 2 * rest ≥ unit)
    | "until", [stop] => let stop := toInteger stop; pure (some (.list (steps 0 stop (if stop < 0 then -1 else 1)).toArray))
    | "untilStep", [start, stop, step] => pure (some (.list (steps (toInteger start) (toInteger stop) (toInteger step)).toArray))
    | _, _ => pure none

def collectionFunction : String → List Value → RenderM (Option Value)
  | name, arguments => do
    let name := if name.startsWith "must" then (name.drop 4).toString.decapitalize else name
    let list (items : Array Value) : RenderM (Option Value) := pure (some (.list items))
    match name, arguments with
    | "list", values | "tuple", values => list values.toArray
    | "append", [value, item] | "push", [value, item] => list ((← itemsOf value).push item)
    | "prepend", [value, item] => list (#[item] ++ (← itemsOf value))
    | "concat", values => list ((← values.mapM itemsOf).foldl (· ++ ·) #[])
    | "first", [value] => return some ((← itemsOf value)[0]?.getD .null)
    | "last", [value] => return some ((← itemsOf value).back?.getD .null)
    | "rest", [value] => do list ((← itemsOf value).extract 1)
    | "initial", [value] => list (← itemsOf value).pop
    | "reverse", [value] => list (← itemsOf value).reverse
    | "slice", .text text :: bounds =>
      let stop := (bounds[1]?.map toInteger).getD text.length
      return some (.text ((text.take stop.toNat).drop ((bounds.head?.map toInteger).getD 0).toNat).toString)
    | "slice", value :: bounds => do
      let items ← itemsOf value
      list (slice items ((bounds.head?.map toInteger).getD 0) ((bounds[1]?.map toInteger).getD items.size))
    | "compact", [value] => do list (← (← itemsOf value).filterM fun item => return !(← isEmpty item))
    | "uniq", [value] => do
      let mut kept := #[]
      for item in ← itemsOf value do unless ← kept.anyM (equal item) do kept := kept.push item
      list kept
    | "without", value :: excluded => do
      list (← (← itemsOf value).filterM fun item => return !(← excluded.anyM (equal item)))
    | "has", [item, value] => return some (.bool (← (← itemsOf value).anyM (equal item)))
    | "sortAlpha", [value] => do list (((← strings value).mergeSort (· ≤ ·)).map .text).toArray
    | "toStrings", [value] => do list ((← strings value).map .text).toArray
    | "chunk", [size, value] => do
      let items ← itemsOf value
      let size := max (toInteger size).toNat 1
      list ((List.range ((items.size + size - 1) / size)).map fun index => .list (items.extract (index * size) ((index + 1) * size))).toArray
    | "dict", values => return some (← object (← pairs values))
    | "get", [value, key] => return some (((← fieldsOf (← dictionary value)).get? (← asText key)).getD (.text ""))
    | "set", [value, key, item] => do
      updateFields (← dictionary value) (·.insert (← asText key) item)
      return some value
    | "unset", [value, key] => do
      updateFields (← dictionary value) (·.erase (← asText key))
      return some value
    | "hasKey", [value, key] => return some (.bool ((← fieldsOf (← dictionary value)).contains (← asText key)))
    | "keys", values => do
      list ((← values.mapM fun value => return (← fieldsOf (← dictionary value)).keys.map Value.text).flatten).toArray
    | "values", [value] => do list ((← fieldsOf (← dictionary value)).toList.map (·.2)).toArray
    | "pluck", key :: values => do
      list ((← values.filterMapM fun value => return (← fieldsOf (← dictionary value)).get? (← asText key))).toArray
    | "pick", value :: keys => do
      let fields ← fieldsOf (← dictionary value)
      return some (← object (← keys.filterMapM fun key => do
        let key ← asText key
        return (fields.get? key).map (key, ·)))
    | "omit", value :: keys => do
      let keys ← keys.mapM asText
      return some (← allocate ((← fieldsOf (← dictionary value)).filter fun key _ => !keys.contains key))
    | "deepCopy", [value] => return some (← copied value)
    | "merge", target :: sources => do
      for source in sources do merge false (← dictionary target) (← dictionary source)
      return some target
    | "mergeOverwrite", target :: sources => do
      for source in sources do merge true (← dictionary target) (← dictionary source)
      return some target
    | "dig", arguments => do
      let target :: fallback :: keys := arguments.reverse | throw "dig needs a key, a default and a map"
      return some (← digging target fallback keys.reverse)
    | "toYaml", [value] => return some (.text (trimmed (Yaml.document (← toJson value))))
    | "toYamlPretty", [value] => return some (.text (trimmed (Yaml.document (← toJson value))))
    | "toJson", [value] => return some (.text (json true (← toJson value)))
    | "toRawJson", [value] => return some (.text (json false (← toJson value)))
    | "toPrettyJson", [value] => return some (.text (prettyJson "" (← toJson value)))
    | "fromYaml", [value] => return some (← parsed readYaml (Json.mkObj []) value)
    | "fromJson", [value] => return some (← parsed Json.parse (Json.mkObj []) value)
    | "fromYamlArray", [value] => return some (← parsed readYaml (.arr #[]) value)
    | "fromJsonArray", [value] => return some (← parsed Json.parse (.arr #[]) value)
    | _, _ => return none
where
  trimmed (text : String) : String := if text.endsWith "\n" then (text.take (text.length - 1)).toString else text
  parsed (parse : String → Except String Json) (empty : Json) (value : Value) : RenderM Value := do
    match parse (← asText value) with
    | .ok .null => ofJson empty
    | .ok json => ofJson json
    | .error message => if empty matches .arr _ then return .list #[.text message] else object [("Error", .text message)]
  pairs : List Value → RenderM (List (String × Value))
    | key :: value :: rest => return (← printed key, value) :: (← pairs rest)
    | [key] => return [(← printed key, .text "")]
    | [] => return []
  digging (target fallback : Value) : List Value → RenderM Value
    | [] => return target
    | key :: rest => do
      match (← fieldsOf (← dictionary target)).get? (← asText key) with
      | some value => digging value fallback rest
      | none => return fallback

def generalFunction : String → List Value → RenderM (Option Value)
  | name, arguments => do
    let truth (value : Bool) : RenderM (Option Value) := pure (some (.bool value))
    match name, arguments with
    | "not", [value] => truth (← isEmpty value)
    | "eq", first :: others => truth (← others.anyM (same first))
    | "ne", [first, second] => truth (!(← same first second))
    | "lt", [first, second] => truth (← less first second)
    | "ge", [first, second] => truth (!(← less first second))
    | "gt", [first, second] => truth (← less second first)
    | "le", [first, second] => truth (!(← less second first))
    | "len", [.text text] => return some (.integer text.utf8ByteSize)
    | "len", [.map reference] => return some (.integer (← fieldsOf reference).size)
    | "len", [.null] => throw "len of nil pointer"
    | "len", [value] => return some (.integer (← itemsOf value).size)
    | "index", value :: keys => return some (← keys.foldlM indexed value)
    | "default", [fallback] => return some fallback
    | "default", [fallback, value] => return some (if ← isEmpty value then fallback else value)
    | "empty", [value] => truth (← isEmpty value)
    | "coalesce", values => return some ((← values.findM? fun value => return !(← isEmpty value)).getD .null)
    | "all", values => truth (← values.allM fun value => return !(← isEmpty value))
    | "any", values => truth (← values.anyM fun value => return !(← isEmpty value))
    | "ternary", [yes, no, condition] => return some (if condition matches .bool true then yes else no)
    | "required", [message, value] =>
      if value matches .null | .text "" then throw (← asText message) else return some value
    | "fail", [message] => throw (← asText message)
    | "kindOf", [value] => return some (.text value.kind)
    | "typeOf", [value] => return some (.text value.type)
    | "kindIs", [.text kind, value] => truth (kind == value.kind)
    | "typeIs", [.text type, value] => truth (type == value.type)
    | "typeIsLike", [.text type, value] => truth (type == value.type || type == "*" ++ value.type)
    | "deepEqual", [first, second] => truth (← equal first second)
    | "lookup", _ => return some (← object [])
    | "getHostByName", _ => return some (.text "")
    | _, _ => return none
where
  indexed (value key : Value) : RenderM Value := do
    match value, key with
    | .map reference, .text key => return ((← fieldsOf reference).get? key).getD .null
    | .null, _ => throw "index of untyped nil"
    | value, key => do
      let items ← itemsOf value
      let position := toInteger key
      if position < 0 || position ≥ items.size then throw s!"index out of range: {position}"
      return items[position.toNat]!

def builtin (name : String) (arguments : List Value) : RenderM Value := fun environment state =>
  (compute environment state).mapError fun message => if ["fail", "required"].contains name then message else s!"{name}: {message}"
where
  generated (value : Value) : Bool := match value with
    | .text text => text.contains generatedValue
    | _ => false
  compute : RenderM Value := do
    if generators.contains name then return placeholder
    if certificates.contains name then return ← object [("Cert", placeholder), ("Key", placeholder)]
    if let (true, [change, date]) := (["dateModify", "date_modify", "mustDateModify"].contains name, arguments) then
      match duration? (← asText change) with
      | some 0 => return date
      | some _ => return .text s!"{← printed date}{← printed change}"
      | none => if name == "mustDateModify" then throw s!"invalid duration {← printed change}" else return date
    if transforming.contains name && arguments.any generated then return placeholder
    if let some value ← generalFunction name arguments then return value
    if let some value ← textFunction name arguments then return value
    if let some value ← numberFunction name arguments then return value
    if let some value ← collectionFunction name arguments then return value
    throw s!"not supported by togepi for arguments of types {", ".intercalate (arguments.map (·.type))}"

inductive Flow
  | done | leave | next
  deriving BEq

mutual

partial def evaluate (dot : Value) : Expression → RenderM Value
  | .dot => pure dot
  | .constant .nothing => pure .null
  | .constant (.boolean value) => pure (.bool value)
  | .constant (.integer value) => pure (.integer value)
  | .constant (.decimal value) => pure (.float (normalized value))
  | .text value => pure (.text value)
  | .variable name => getVariable name
  | .group value => evaluate dot value
  | .field target name => do
    let value ← evaluate dot target
    if value matches .null && !target matches .field _ _ then return .null
    select value name
  | .invoke (.field target method) arguments => do
    let value ← evaluate dot target
    let arguments ← arguments.mapM (evaluate dot)
    invoke value method arguments
  | .invoke _ _ => throw "can't give arguments to a value that isn't a function"
  | .call "and" arguments => shortened dot (fun value => return ← isEmpty value) arguments
  | .call "or" arguments => shortened dot (fun value => return !(← isEmpty value)) arguments
  | .call "include" [name, context] => do
    let name ← asText (← evaluate dot name)
    let context ← evaluate dot context
    return .text (← captured (enter name context))
  | .call "tpl" [source, context] => do
    let source ← asText (← evaluate dot source)
    let context ← evaluate dot context
    if !source.contains "{{" then return .text source
    let parsed ← Template.parse source
    return .text ((← captured (withReader (define parsed.definitions) (run context parsed.nodes))).replace "<no value>" "")
  | .call name arguments => do builtin name (← arguments.mapM (evaluate dot))
where
  define (definitions : List (String × List Node)) (environment : Environment) : Environment :=
    { environment with definitions := definitions.foldr (fun (name, body) known => known.insert name body) environment.definitions }

partial def shortened (dot : Value) (stops : Value → RenderM Bool) : List Expression → RenderM Value
  | [] => pure .null
  | [last] => evaluate dot last
  | first :: rest => do
    let value ← evaluate dot first
    if ← stops value then return value else shortened dot stops rest

partial def invoke (value : Value) (method : String) (arguments : List Value) : RenderM Value := do
  match value, method, arguments with
  | .apis, "Has", [.text version] => return .bool ((← read).apiVersions.contains version)
  | .files entries, "Get", [.text name] => return .text ((entries.lookup name).getD "")
  | .files entries, "GetBytes", [.text name] => return .text ((entries.lookup name).getD "")
  | .files entries, "Glob", [.text pattern] => return .files (entries.filter fun (name, _) => globbed pattern.toList name.toList)
  | .files entries, "Lines", [.text name] =>
    let lines := ((entries.lookup name).getD "").splitOn "\n"
    return .list ((if lines.getLast? == some "" then lines.dropLast else lines).map Value.text).toArray
  | .map version, "Compare", [.map other] => do
    let parsed (reference : Nat) : RenderM SemVer := do semver (← printed (((← fieldsOf reference).get? "Original").getD .null))
    return .integer (match compare (← parsed version) (← parsed other) with | .lt => -1 | .eq => 0 | .gt => 1)
  | value, method, _ => throw s!"togepi doesn't support calling {method} on a {value.type}"

partial def enter (name : String) (context : Value) : RenderM Unit := do
  let some body := (← read).definitions.get? name | throw s!"no template \"{name}\""
  if (← get).depth > 900 then throw s!"template {name} includes itself without end"
  run context body

partial def run (context : Value) (body : List Node) : RenderM Unit := do
  let variables := (← get).variables
  modify fun s => { s with variables := [("", context)], depth := s.depth + 1 }
  discard <| execute context body
  modify fun s => { s with variables, depth := s.depth - 1 }

partial def execute (dot : Value) : List Node → RenderM Flow
  | [] => pure .done
  | node :: rest => do
    match node with
    | .text text => write text; execute dot rest
    | .documents objects => do
      if (← get).depth > 1 then write ("\n---\n".intercalate (objects.map Yaml.document))
      else modify fun s => { s with objects := s.objects ++ objects.toArray }
      execute dot rest
    | .leave next => return if next then .next else .leave
    | .output value => do
      match ← evaluate dot value with
      | .null => write "<no value>"
      | value => write (← printed value)
      execute dot rest
    | .declare name value => do declare name (← evaluate dot value); execute dot rest
    | .assign name value => do assign name (← evaluate dot value); execute dot rest
    | .block kind names subject body otherwise => do
      let flow ← within do
        let value ← evaluate dot subject
        match kind with
        | .if | .with =>
          if let [name] := names then declare name value
          if ← isEmpty value then execute dot otherwise
          else execute (if kind == .with then value else dot) body
        | .range => do
          let entries ← entriesOf value
          if entries.isEmpty then execute dot otherwise else iterate names body entries
      if flow == .done then execute dot rest else return flow

partial def entriesOf : Value → RenderM (List (Value × Value))
  | .null => pure []
  | .integer count => pure ((List.range count.toNat).map fun (index : Nat) => (.integer index, .integer index))
  | .map reference => return (← fieldsOf reference).toList.map fun (key, value) => (.text key, value)
  | .files entries => pure (entries.map fun (name, text) => (.text name, .text text))
  | .list items => pure (items.toList.zipIdx.map fun (item, index) => (.integer index, item))
  | value => throw s!"range can't iterate over a {value.type}"

partial def iterate (names : List String) (body : List Node) : List (Value × Value) → RenderM Flow
  | [] => pure .done
  | (key, value) :: rest => do
    let flow ← within do
      match names with
      | [name] => declare name value
      | [first, second] => declare first key; declare second value
      | _ => pure ()
      execute value body
    if flow == .leave then return .done else iterate names body rest

end

end Togepi.Helm
