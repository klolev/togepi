module

public import Togepi.Core.Object
public import Togepi.Core.Base64

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

inductive Connection where
  | supplied
  | stored (ns : Namespace) (name key : String)
  | platform (name : String)
  deriving DecidableEq, Repr

structure Cluster where
  name : String
  deriving DecidableEq, Repr

instance : Coe String Cluster := ⟨fun name => { name }⟩

instance : ToString Cluster := ⟨(·.name)⟩

structure ClusterNode where
  name : String
  parent : Option String := none
  connection : Connection := .supplied
  deriving DecidableEq, Repr

structure LiveObject where
  cluster : Option Cluster
  id : ObjectId
  deriving DecidableEq

instance : ToString LiveObject := ⟨fun live => s!"{live.id}{(live.cluster.map (s!" in {·}")).getD ""}"⟩

/-- A value that isn't in the code: someone supplies it, or its producers make it. -/
structure External extends LiveObject where
  producers : Option (List ObjectId) := none
  optional : Bool := false
  fields : List KeyField

def External.within (cluster : Option Cluster) (external : External) : External :=
  { external with cluster := external.cluster <|> cluster }

def isSecret (id : ObjectId) : Bool := id.gvk == ⟨"", "v1", "Secret"⟩

def storedPairs (object : Json) : Option (List (String × String)) := do
  let .obj data := object.getObjValD "data" | some []
  data.toList.mapM fun (key, value) => do
    let text ← value.getStr?.toOption
    if object.getObjValD "kind" == Json.str "Secret" then return (key, ← String.fromUTF8? (← base64Decode text)) else return (key, text)

def suppliedLabel : String := "togepi.dev/supplied"

def supplied (object : Json) : Bool :=
  ((object.getObjValD "metadata").getObjValD "labels").getObjValD suppliedLabel == "true"

def storing (id : ObjectId) (pairs : List (String × String)) : Json :=
  let encode (text : String) := if isSecret id then base64 text.toUTF8 else text
  Json.mkObj
    [ ("apiVersion", toJson id.gvk.apiVersion), ("kind", toJson id.gvk.kind)
    , ("metadata", compactObject [("name", toJson id.name), ("namespace", toJson id.ns), ("labels", Json.mkObj [(suppliedLabel, "true")])])
    , ("data", Json.mkObj (pairs.map fun (key, text) => (key, toJson (encode text)))) ]

/-- What's wrong with the stored fields: the ones that are absent, and the ones that can't be read. -/
def External.faults (external : External) (object : Option Json) : List String × List String :=
  if external.optional && object.isNone then ([], []) else
  let pairs := (object.bind storedPairs).getD []
  ((external.fields.filter fun field => !field.optional && (pairs.lookup field.name).isNone).map (·.name),
   external.fields.filterMap fun field => do
    let text ← pairs.lookup field.name
    if field.accepts text then none else some s!"{field.name} should be {field.expects}")

def External.sample (external : External) (second : Bool := false) : Json :=
  storing external.id <| external.fields.map fun field =>
    let label := ((external.id.ns.map (· ++ "/")).getD "") ++ s!"{external.id.name}.{field.name}"
    (field.name, if second then (field.samples label).2 else (field.samples label).1)

structure Read (α : Type) where
  externals : List External
  run : (LiveObject → Option Json) → Option α

@[irreducible] def Read.pure (value : α) : Read α := ⟨[], fun _ => some value⟩

@[irreducible] def Read.map (f : β → α) (read : Read β) : Read α := ⟨read.externals, fun lookup => f <$> read.run lookup⟩

@[irreducible] def Read.seq (f : Read (β → α)) (read : Unit → Read β) : Read α :=
  ⟨f.externals ++ (read ()).externals, fun lookup => f.run lookup <*> (read ()).run lookup⟩

instance : Applicative Read where
  pure := Read.pure
  map := Read.map
  seq := Read.seq

@[irreducible] def Read.select (choice : Read (β ⊕ α)) (handler : Read (β → α)) : Read α :=
  ⟨choice.externals ++ handler.externals, fun lookup => do
    match ← choice.run lookup with
    | .inr value => return value
    | .inl value => return (← handler.run lookup) value⟩

def Read.reads (read : Read α) : List LiveObject := read.externals.map (·.toLiveObject)

inductive ValueSource (K : Type) where
  | fixed (data : K)
  | input
  | output (producers : List ObjectId)

/-- Data the manifest uses, from the code, from whoever supplies it, or from what produces it. -/
structure Value (K : Type) (ns : Namespace) where
  name : String
  source : ValueSource K

namespace Value

def fixed (name : String) (data : K) : Value K ns := ⟨name, .fixed data⟩
def input (name : String) : Value K ns := ⟨name, .input⟩

def id [Keys K] (value : Value K ns) : ObjectId :=
  ⟨⟨"", "v1", if Keys.sensitive K then "Secret" else "ConfigMap"⟩, value.name, some ns⟩

@[irreducible] def fetch (K : Type) [Keys K] (external : External) : Read K :=
  ⟨[external], fun lookup => lookup external.toLiveObject >>= storedPairs >>= Keys.ofList⟩

@[irreducible] def fetch? (K : Type) [Keys K] (external : External) : Read (Option K) :=
  ⟨[external], fun lookup => some (lookup external.toLiveObject >>= storedPairs >>= Keys.ofList)⟩

def read [Keys K] (value : Value K ns) (cluster : Option Cluster := none) : Read K :=
  match value.source with
  | .fixed data => Read.pure data
  | .input => fetch K { cluster, id := value.id, fields := Keys.fields K }
  | .output producers => fetch K { cluster, id := value.id, producers := some producers, fields := Keys.fields K }

def read? [Keys K] (value : Value K ns) (cluster : Option Cluster := none) : Read (Option K) :=
  match value.source with
  | .fixed data => Read.pure (some data)
  | .input => fetch? K { cluster, id := value.id, optional := true, fields := Keys.fields K }
  | .output producers => fetch? K { cluster, id := value.id, optional := true, producers := some producers, fields := Keys.fields K }

def object [Keys K] (value : Value K ns) (data : K) : Json :=
  let secret := Keys.sensitive K
  compactObject
    [ ("apiVersion", "v1"), ("kind", if secret then "Secret" else "ConfigMap")
    , ("metadata", compactObject [("name", toJson value.name), ("namespace", toJson ns)])
    , ("type", if secret then "Opaque" else .null)
    , (if secret then "stringData" else "data", (Keys.toStringMap data).toJsonWith toJson) ]

end Value

structure ValueKey (K : Type) [Keys K] (ns : Namespace) where
  value : Value K ns
  key : Keys.Key K

def Value.key [Keys K] (value : Value K ns) (key : Keys.Key K) : ValueKey K ns := ⟨value, key⟩

def Connection.secret [Keys K] (key : ValueKey K ns) (_sensitive : Keys.sensitive K = true := by decide) : Connection :=
  .stored ns key.value.name (Keys.name key.key)

def Cluster.read [Keys K] (cluster : Cluster) (value : Value K ns) : Read K := value.read cluster
def Cluster.read? [Keys K] (cluster : Cluster) (value : Value K ns) : Read (Option K) := value.read? cluster

/-- A read inside a namespaced block, where values can depend on the namespace. -/
def Ambient (α : Type) : Type := Namespace → Read α

instance : Applicative Ambient where
  pure value := fun _ => Read.pure value
  map f read := fun ns => Read.map f (read ns)
  seq f read := fun ns => Read.seq (f ns) fun later => read later ns

/-- What can stand on the right of `←`. -/
class Reads (source : Type) (effect : Type → Type) (α : outParam Type) where
  reads : source → effect α

instance (priority := low) : Reads (f α) f α := ⟨fun value => value⟩
instance : Reads (Read α) Ambient α := ⟨fun read _ => read⟩
instance [Keys K] : Reads (Value K ns) Read K := ⟨(·.read)⟩
instance [Keys K] : Reads (Value K ns) Ambient K := ⟨fun value _ => value.read⟩
instance [Keys K] : Reads ((ns : Namespace) → Value K ns) Ambient K := ⟨fun value ns => (value ns).read⟩

end Togepi
