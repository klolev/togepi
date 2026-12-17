module

public import Togepi.Core.Keys
public import Togepi.Core.Kind

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

def compactObject (fields : List (String × Json)) : Json :=
  Json.mkObj <| fields.filter fun
    | (_, .null) | (_, .arr #[]) => false
    | _ => true

@[noinline] def optionalField [ToJson α] (name : String) (value : Option α) : Option (String × Json) :=
  value.map (name, toJson ·)

def generatedValue : String := "<generated-on-apply>"

structure Metadata (l a : Type) where
  name : String
  labels : l := by exact {}
  annotations : a := by exact {}
  recreateOnChange : Bool := false
  restartOnChange : Bool := true

def Metadata.toJson [Keys l] [Keys a] (m : Metadata l a) (ns : Option Namespace) : Json :=
  compactObject
    [ ("name", Lean.toJson m.name), ("namespace", Lean.toJson ns)
    , ("labels", (Keys.toStringMap m.labels).toJsonWith Lean.toJson)
    , ("annotations", (Keys.toStringMap m.annotations).toJsonWith Lean.toJson) ]

structure Object {N : Type} (α : N → Type) (ns : N) (l : Type := StringMap) (a : Type := StringMap) where
  metadata : Metadata l a
  body : α ns

structure Reference {N : Type} (α : N → Type) (ns : N) where
  private mk ::
  name : String

structure KeyRef {N : Type} (α : N → Type) [HasKeys α] (ns : N) where
  private mk ::
  name : String
  key : Keys.Key (HasKeys.Data α)

def Object.of (α : N → Type) (ns : N) (o : Object α ns) : Object α ns := o

@[no_expose] def Object.ref (o : Object α ns l a) : Reference α ns := ⟨o.metadata.name⟩

@[no_expose] def Reference.existing (name : String) : Reference α ns := ⟨name⟩

@[no_expose] def Reference.key [HasKeys α] (r : Reference α ns) (key : Keys.Key (HasKeys.Data α)) : KeyRef α ns :=
  ⟨r.name, key⟩

@[no_expose] def Object.key [HasKeys α] (o : Object α ns l a) (key : Keys.Key (HasKeys.Data α)) : KeyRef α ns :=
  o.ref.key key

def Reference.id [Scope N] [Kind α] (r : Reference (N := N) α ns) : ObjectId :=
  ⟨Kind.gvk α, r.name, Scope.namespace? ns⟩

def Object.id [Scope N] [Kind α] (o : Object (N := N) α ns l a) : ObjectId := o.ref.id

instance [Scope N] [Kind α] [ToJson (α ns)] [Keys l] [Keys a] :
    ToJson (Object (N := N) α ns l a) where
  toJson o := (toJson o.body).mergeObj <| Json.mkObj
    [ ("apiVersion", toJson (Kind.gvk α).apiVersion)
    , ("kind",       toJson (Kind.gvk α).kind)
    , ("metadata",   o.metadata.toJson (Scope.namespace? ns)) ]

end Togepi
