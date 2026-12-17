module

public import Lean.Data.Json
public import Togepi.Semver

@[expose] public section

open Lean (Json toJson)

namespace Togepi.History

abbrev Definitions := List (String × Json)

def escape (segment : String) : String := (segment.replace "~" "~0").replace "/" "~1"

def unescape (segment : String) : String := (segment.replace "~1" "/").replace "~0" "~"

def operation (kind path : String) (value : Option Json := none) : Json :=
  Json.mkObj ([("op", toJson kind), ("path", toJson path)] ++ (value.map (("value", ·))).toList)

def valueAt (json : Json) (path : String) : Json :=
  ((path.splitOn "/").drop 1).foldl (init := json) fun value segment => match value with
    | .arr items => (segment.toNat?.bind (items[·]?)).getD .null
    | value => value.getObjValD (unescape segment)

partial def diff (old new : Json) (path : String := "") : List Json :=
  match old, new with
  | .obj before, .obj after =>
    (before.toList.filter fun (key, _) => (after.get? key).isNone).map (fun (key, _) => operation "remove" s!"{path}/{escape key}")
      ++ after.toList.flatMap fun (key, value) => match before.get? key with
        | some previous => diff previous value s!"{path}/{escape key}"
        | none => [operation "add" s!"{path}/{escape key}" value]
  | .arr before, .arr after =>
    if before.size == after.size then (before.zip after).toList.zipIdx.flatMap fun ((a, b), index) => diff a b s!"{path}/{index}"
    else if old == new then [] else [operation "replace" path new]
  | _, _ => if old == new then [] else [operation "replace" path new]

partial def change (json : Json) : List String → (Option Json → Except String (Option Json)) → Except String Json
  | [], update => do
    match ← update (some json) with
    | some value => pure value
    | none => throw "can't remove the whole document"
  | [segment], update => match json with
    | .obj fields => do
      match ← update (fields.get? segment) with
      | some value => pure (.obj (fields.insert segment value))
      | none => pure (.obj (fields.erase segment))
    | .arr items => do
      let some index := segment.toNat? | throw s!"{segment} isn't an index"
      match ← update items[index]? with
      | some value => if index < items.size then pure (.arr (items.set! index value)) else pure (.arr (items.push value))
      | none => pure (.arr (items.eraseIdxIfInBounds index))
    | _ => throw s!"can't change {segment} of a scalar"
  | segment :: rest, update => match json with
    | .obj fields => do
      let some inner := fields.get? segment | throw s!"{segment} is missing"
      pure (.obj (fields.insert segment (← change inner rest update)))
    | .arr items => do
      let some inner := segment.toNat?.bind (items[·]?) | throw s!"{segment} is missing"
      pure (.arr (items.set! segment.toNat! (← change inner rest update)))
    | _ => throw s!"can't change {segment} of a scalar"

def patch (document : Json) (operations : List Json) : Except String Json :=
  operations.foldlM (init := document) fun document operation => do
    let kind ← operation.getObjValAs? String "op"
    let path ← operation.getObjValAs? String "path"
    let segments := ((path.splitOn "/").drop 1).map unescape
    match kind with
    | "remove" => change document segments fun _ => pure none
    | _ => change document segments fun _ => some <$> operation.getObjVal? "value"

structure Entry where
  version : String
  changes : List (String × Json)

def Entry.toJson (entry : Entry) : Json :=
  Json.mkObj [("version", Lean.toJson entry.version), ("definitions", Json.mkObj entry.changes)]

def Entry.ofJson (json : Json) : Except String Entry := do
  let version ← json.getObjValAs? String "version"
  let changes := match json.getObjValD "definitions" with
    | .obj fields => fields.toList
    | _ => []
  return ⟨version, changes⟩

def recordChanges (newer older : Definitions) : List (String × Json) :=
  (older.filterMap fun (name, definition) => match newer.lookup name with
      | some current =>
        let operations := diff current definition
        if operations.isEmpty then none else some (name, Json.mkObj [("patch", .arr operations.toArray)])
      | none => some (name, Json.mkObj [("definition", definition)]))
    ++ (newer.filter fun (name, _) => (older.lookup name).isNone).map fun (name, _) => (name, Json.mkObj [("absent", true)])

def rebuild (newer : Definitions) (changes : List (String × Json)) : Except String Definitions := do
  let kept ← newer.filterMapM fun (name, definition) => do
    match changes.lookup name with
    | none => pure (some (name, definition))
    | some change =>
      if change.getObjValD "absent" == true then pure none
      else match change.getObjValD "patch" with
        | .arr operations => some <$> (name, ·) <$> patch definition operations.toList
        | _ => throw s!"{name}: unknown change"
  let added := changes.filterMap fun (name, change) => match change.getObjValD "definition" with
    | .null => none
    | definition => some (name, definition)
  return kept ++ added

def versions (current : Definitions) (entries : List Entry) : Except String (List (String × Definitions)) := do
  let (_, result) ← entries.foldlM (init := (current, [])) fun (newer, result) entry => do
    let older ← rebuild newer entry.changes
    return (older, result ++ [(entry.version, older)])
  return result

def chain (current : Definitions) (retained : List (String × Definitions)) : List Entry :=
  let (_, entries) := retained.foldl (init := (current, [])) fun (newer, entries) (version, older) =>
    (older, entries ++ [⟨version, recordChanges newer older⟩])
  entries

def advance (previous : String) (previousDefinitions : Definitions) (entries : List Entry) (current : String)
    (currentDefinitions : Definitions) : Except String (List Entry) := do
  if previous == current then return entries
  let retained := (previous, previousDefinitions) :: (← versions previousDefinitions entries)
  let newer (a b : String × Definitions) : Bool := match SemVer.parse? a.1, SemVer.parse? b.1 with
    | some first, some second => first.compare second != .lt
    | _, _ => a.1 ≥ b.1
  return chain currentDefinitions ((retained.filter (·.1 != current)).mergeSort newer)

def keep (current : Definitions) (entries : List Entry) (versions : List String) : Except String (List Entry) := do
  return chain current ((← History.versions current entries).filter (versions.contains ·.1))

def read (path : System.FilePath) : IO (List (String × List Entry)) := do
  unless ← path.pathExists do return []
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let .obj dependencies := json.getObjValD "dependencies" | return []
  dependencies.toList.mapM fun (name, entries) => do
    let .arr entries := entries | throw <| .userError s!"{path}: {name} isn't a list"
    return (name, ← IO.ofExcept (entries.toList.mapM Entry.ofJson))

def write (path : System.FilePath) (history : List (String × List Entry)) : IO Unit :=
  let kept := history.filter (!·.2.isEmpty)
  if kept.isEmpty then do if ← path.pathExists then IO.FS.removeFile path
  else IO.FS.writeFile path ((Json.mkObj [("dependencies", Json.mkObj (kept.map fun (name, entries) =>
    (name, .arr (entries.toArray.map Entry.toJson))))]).pretty ++ "\n")

end Togepi.History
