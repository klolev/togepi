module

public import Togepi.Helm.Evaluate
public import Togepi.Codegen

@[expose] public section

open Lean (Json)

namespace Togepi.Helm

open Template (Node)

structure Capabilities where
  version : String := "v1.37.4"
  apiVersions : List String := ["v1", "admissionregistration.k8s.io/v1", "apiextensions.k8s.io/v1", "apps/v1", "authentication.k8s.io/v1",
    "authorization.k8s.io/v1", "autoscaling/v1", "autoscaling/v2", "batch/v1", "certificates.k8s.io/v1", "coordination.k8s.io/v1",
    "discovery.k8s.io/v1", "events.k8s.io/v1", "flowcontrol.apiserver.k8s.io/v1", "networking.k8s.io/v1", "node.k8s.io/v1",
    "policy/v1", "rbac.authorization.k8s.io/v1", "resource.k8s.io/v1", "scheduling.k8s.io/v1", "storage.k8s.io/v1"]

structure Package where
  name : String
  metadata : Json
  values : Json := .null
  schema : Json := .null
  conditions : List (List String) := []
  tags : List String := []
  templates : List (String × List Node) := []
  definitions : List (String × List Node) := []
  files : List (String × String) := []
  crds : List Json := []
  children : List Package := []
  deriving Inhabited

namespace Package

partial def toJson (package : Package) : Json :=
  let bodies (entries : List (String × List Node)) : Json :=
    .arr (entries.map fun (name, body) => Json.arr #[.str name, .arr (body.map Node.toJson).toArray]).toArray
  Json.mkObj
    [ ("name", .str package.name), ("metadata", package.metadata), ("values", package.values)
    , ("conditions", Lean.toJson package.conditions), ("tags", Lean.toJson package.tags)
    , ("templates", bodies package.templates), ("definitions", bodies package.definitions)
    , ("files", Json.mkObj (package.files.map fun (name, text) => (name, .str text))), ("crds", .arr package.crds.toArray)
    , ("children", .arr (package.children.map toJson).toArray) ]

partial def ofJson (json : Json) : Except String Package := do
  let bodies (key : String) : Except String (List (String × List Node)) := do
    (← json.getObjValAs? (List Json) key).mapM fun
      | .arr #[.str name, .arr body] => return (name, ← body.toList.mapM Node.ofJson)
      | _ => throw "bad template data"
  let files := match json.getObjValD "files" with
    | .obj files => files.toList.filterMap fun (name, text) => text.getStr?.toOption.map (name, ·)
    | _ => []
  return {
    name := ← json.getObjValAs? String "name", metadata := json.getObjValD "metadata", values := json.getObjValD "values"
    conditions := ← json.getObjValAs? _ "conditions", tags := ← json.getObjValAs? _ "tags"
    templates := ← bodies "templates", definitions := ← bodies "definitions", files
    crds := ← json.getObjValAs? _ "crds", children := ← (← json.getObjValAs? (List Json) "children").mapM ofJson }

def load (source : String) : Except String Package := do ofJson (← Json.parse source)

partial def all (package : Package) (path : List String := []) : List (List String × Package) :=
  (path, package) :: package.children.flatMap fun child => child.all (path ++ [child.name])

partial def calls (package : Package) (function : String) : Bool :=
  ((package.templates ++ package.definitions).any fun (_, body) =>
    ((Json.arr (body.map Node.toJson).toArray).compress).contains s!"[\"c\",\"{function}\"")
  || package.children.any (·.calls function)

end Package

def entries : Json → List (String × Json)
  | .obj fields => fields.toList
  | _ => []

def isTable (json : Json) : Bool := json matches .obj _

partial def coalesceTables (keepNull : Bool) (values defaults : Json) : Json :=
  (entries defaults).foldl (init := values) fun values (key, fallback) =>
    match values.getObjVal? key with
    | .error _ => values.setObjVal! key fallback
    | .ok .null => if keepNull then values else remove values key
    | .ok value => if isTable value && isTable fallback then values.setObjVal! key (coalesceTables keepNull value fallback) else values
where
  remove (json : Json) (key : String) : Json := Json.mkObj ((entries json).filter (·.1 != key))

partial def coalesceGlobals (child parent : Json) : Json :=
  let globals (json : Json) := match json.getObjValD "global" with
    | .obj fields => Json.obj fields
    | _ => Json.mkObj []
  child.setObjVal! "global" <| (entries (globals parent)).foldl (init := globals child) fun merged (key, value) =>
    match value, merged.getObjVal? key with
    | .obj _, .ok existing => if isTable existing then merged.setObjVal! key (coalesceTables false value existing) else merged
    | .obj _, .error _ => merged.setObjVal! key value
    | value, .ok existing => if isTable existing then merged else merged.setObjVal! key value
    | value, .error _ => merged.setObjVal! key value

partial def coalesceDefaults (package : Package) (values : Json) : Json :=
  let children := package.children.map (·.name)
  (entries package.values).foldl (init := values) fun values (key, fallback) =>
    match values.getObjVal? key with
    | .error _ => values.setObjVal! key fallback
    | .ok .null => Json.mkObj ((entries values).filter (·.1 != key))
    | .ok value => if isTable value && isTable fallback
        then values.setObjVal! key (coalesceTables (children.contains key) value fallback) else values

def at? (json : Json) (path : List String) : Option Json :=
  path.foldlM (init := json) fun json name => (json.getObjVal? name).toOption

def enabled (parent : Json) (child : Package) : Bool :=
  let tagged := child.tags.filterMap fun tag => match at? parent ["tags", tag] with
    | some (.bool value) => some value
    | _ => none
  match child.conditions.findSome? (fun path => match at? parent path with | some (.bool value) => some value | _ => none) with
  | some value => value
  | none => tagged.isEmpty || tagged.any id

partial def assembled (package : Package) (values : Json) : Package × Json :=
  let values := coalesceDefaults package (if isTable values then values else Json.mkObj [])
  let children := package.children.filter (enabled values)
  let (children, values) := children.foldl (init := ([], values)) fun (kept, values) child =>
    let given := values.getObjValD child.name
    let (child, inner) := assembled child (coalesceGlobals (if isTable given then given else Json.mkObj []) values)
    (kept ++ [child], values.setObjVal! child.name inner)
  ({ package with children }, values)

structure Job where
  path : String
  root : Nat
  body : List Node

partial def prepare (package : Package) (base : String) (top : Bool) (shared : List (String × Value)) (values : Value) : RenderM (List Job) := do
  let metadata ← ofJson (package.metadata.setObjVal! "IsRoot" (.bool top))
  let .map root ← object (shared ++ [("Chart", metadata), ("Values", values), ("Files", .files package.files), ("Subcharts", ← object [])])
    | throw "unreachable"
  let jobs := package.templates.map fun (path, body) => { path := s!"{base}/{path}", root, body }
  let children ← package.children.flatMapM fun child => do
    prepare child s!"{base}/charts/{child.name}" false shared (← select values child.name)
  return jobs ++ children

def depth (path : String) : Nat := (path.splitOn "/").length

def later (first second : String) : Bool := depth first > depth second || (depth first == depth second && first > second)

partial def definitionsIn (package : Package) (base : String) : List (String × String × List Node) :=
  package.definitions.map (fun (key, body) => match key.splitOn "\x00" with
      | [path, name] => (s!"{base}/{path}", name, body)
      | _ => (base, key, body))
    ++ package.children.flatMap fun child => definitionsIn child s!"{base}/charts/{child.name}"

partial def templatesIn (package : Package) (base : String) : List (String × String × List Node) :=
  package.templates.map (fun (path, body) => (s!"{base}/{path}", s!"{base}/{path}", body))
    ++ package.children.flatMap fun child => templatesIn child s!"{base}/charts/{child.name}"

partial def crdsIn (package : Package) : List Json := package.crds ++ package.children.flatMap crdsIn

def pieces (output : String) : List String :=
  let (current, read) := (output.splitOn "\n").foldl (init := (([] : List String), ([] : List String))) fun (current, read) line =>
    if line.startsWith "---" then
      ([(line.drop 3).toString], complete current :: read)
    else (line :: current, read)
  (complete current :: read).reverse
where
  complete (lines : List String) : String := ("\n".intercalate lines.reverse).trimAsciiEnd.toString ++ "\n"

def blank (text : String) : Bool :=
  (text.splitOn "\n").all fun line => let line := line.trimAscii.toString; line.isEmpty || line.startsWith "#"

def isTest (object : Json) : Bool :=
  match at? object ["metadata", "annotations", "helm.sh/hook"] with
  | some (.str hook) => (hook.splitOn ",").any fun event => event.trimAscii.toString.startsWith "test"
  | _ => false

def render (package : Package) (values : Json) (release : String) (ns : String) (capabilities : Capabilities := {})
    (answers : Option (Array Json) := none) : Except Stop (List Json) := do
  let supported := (Codegen.str? package.metadata "KubeVersion").getD ""
  if !supported.isEmpty then unless ← satisfies supported capabilities.version do
    throw s!"{package.name} requires Kubernetes {supported}, not {capabilities.version}"
  let (package, values) := assembled package values
  let definitions := (templatesIn package package.name ++ definitionsIn package package.name).mergeSort fun a b => a.1 == b.1 || later a.1 b.1
  let environment : Environment :=
    { definitions := definitions.foldl (fun known (_, name, body) =>
        if known.contains name && body.all (fun | .text text => text.trimAscii.isEmpty | _ => false) then known else known.insert name body) {}
      apiVersions := capabilities.apiVersions, answers }
  let renderAll : RenderM (List Json) := do
    let parts := (withoutV capabilities.version).splitOn "."
    let shared := [
      ("Release", ← ofJson (json% { "Name": $release, "Namespace": $ns, "Service": "Helm", "IsInstall": true, "IsUpgrade": false, "Revision": 1 })),
      ("Capabilities", ← object [
        ("KubeVersion", ← ofJson (json% { "Version": $capabilities.version, "GitVersion": $capabilities.version,
          "Major": $(parts.headD ""), "Minor": $(parts[1]?.getD "") })),
        ("APIVersions", .apis), ("HelmVersion", ← ofJson (json% { "Version": "v4.1.4", "GitVersion": "v4.1.4" }))])]
    let jobs ← prepare package package.name true shared (← ofJson values)
    let mut rendered := #[]
    for job in jobs.mergeSort fun a b => a.path == b.path || later a.path b.path do
      if (baseName job.path).startsWith "_" then continue
      let base := ((job.path.splitOn "/templates/").headD "") ++ "/templates"
      let template ← object [("Name", .text job.path), ("BasePath", .text base)]
      updateFields job.root (·.insert "Template" template)
      let output ← located job.path (captured (run (.map job.root) job.body))
      let documents ← modifyGet fun s => (s.objects, { s with objects := #[] })
      if output.contains binaryMark then throw s!"{job.path}: togepi can only use binary files through b64enc"
      unless job.path.endsWith "NOTES.txt" do rendered := rendered.push (job.path, documents, output.replace "<no value>" "")
    let mut objects := #[]
    for (path, documents, output) in rendered do
      objects := objects ++ documents
      for piece in pieces output do
        if blank piece then continue
        let object ← located path (readYaml piece : Except String Json)
        if object == .null then continue
        if (object.getObjVal? "kind").toOption.isNone then throw s!"{path}: this isn't a Kubernetes object: {(object.compress.take 100)}"
        objects := objects.push object
    return objects.toList
  let (objects, _) ← (renderAll.run environment).run {}
  return (crdsIn package ++ objects).filter (!isTest ·)
where
  located {α : Type} (path : String) (action : RenderM α) : RenderM α := fun environment state =>
    (action environment state).mapError (·.within (s!"{path}: {·}"))

partial def separated (last : Bool) (fresh : Bool) : List Node → List Node × Bool
  | [] => ([], fresh)
  | node :: rest =>
    let final := last && rest.all fun | .text text => blank text | _ => false
    let (nodes, fresh) := match node with
      | .text text => split final fresh text
      | .block kind names subject body otherwise =>
        let (body, first) := separated (final && kind != .range) (fresh && kind != .range) body
        let (otherwise, second) := separated final fresh otherwise
        ([.block kind names subject body otherwise], fresh && first && second)
      | .output _ => ([node], false)
      | _ => ([node], fresh)
    let (rest, fresh) := separated last fresh rest
    (nodes ++ rest, fresh)
where
  isSeparator (line : String) : Bool := line.startsWith "---" && (line.drop 3).toString.trimAscii.isEmpty
  documentOf (text : String) : Option (List Json) :=
    if blank text then some [] else do
      let object ← (readYaml (text.trimAsciiEnd.toString ++ "\n")).toOption
      if (object.getObjVal? "kind").toOption.isSome then some [object] else none
  split (final fresh : Bool) (text : String) : List Node × Bool :=
    let lines := text.splitOn "\n"
    let (groups, current) := lines.zipIdx.foldl (init := (([] : List String), ([] : List String))) fun (groups, current) (line, index) =>
      if isSeparator line && (index > 0 || fresh) && index + 1 < lines.length
      then ("\n".intercalate current.reverse :: groups, []) else (groups, line :: current)
    let tail := "\n".intercalate current.reverse
    let groups := groups.reverse
    let document (known : Bool) (text : String) : List Node :=
      match if known then documentOf text else none with
      | some [] => []
      | some objects => [.documents objects]
      | none => [.text (text ++ "\n---\n")]
    let complete := !groups.isEmpty || fresh
    let ending := if final && complete then match documentOf tail with
        | some [] => [.text "\n"]
        | some objects => [.documents objects]
        | none => [.text tail]
      else [.text tail]
    let leading := match groups with
      | [] => []
      | first :: others => (if fresh then document true first else [.text (first ++ "\n---\n")]) ++ others.flatMap (document true)
    (leading ++ ending, complete && blank tail)

def isCrd (object : Json) : Bool := (object.getObjValAs? String "kind").toOption == some "CustomResourceDefinition"

partial def mentionsCrd : List Node → Bool :=
  List.any (p := fun
    | .text text => text.contains "kind: CustomResourceDefinition"
    | .documents objects => objects.any isCrd
    | .block _ _ _ body otherwise => mentionsCrd body || mentionsCrd otherwise
    | _ => false)

partial def unconditional (nodes : List Node) : List Node := nodes.flatMap fun
  | .block .if _ _ body otherwise =>
    if mentionsCrd body then unconditional body else if mentionsCrd otherwise then unconditional otherwise else []
  | node => [node]

partial def onlyCrds (package : Package) : Package :=
  { package with
    templates := (package.templates.filter (mentionsCrd ·.2)).map fun (path, body) => (path, unconditional body)
    conditions := [], tags := [], children := package.children.map onlyCrds }

def Package.definedCrds (package : Package) : List Json :=
  let alone (path : List String) (chart : Package) : List Json :=
    (onlyCrds { chart with children := [] }).templates.flatMap fun template =>
      (render { chart with templates := [template], conditions := [], tags := [], crds := [] } .null (path.getLastD "release") "default").toOption.getD []
  let found := crdsIn package ++ package.all.flatMap fun (path, chart) => alone path chart
  found.filter isCrd |>.foldl (init := []) fun kept crd =>
    let name (crd : Json) := at? crd ["metadata", "name"]
    if kept.any (name · == name crd) then kept else kept ++ [crd]

end Togepi.Helm
