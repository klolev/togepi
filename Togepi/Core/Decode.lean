module

public import Togepi.Core.KeyMap
public import Togepi.Core.Kind

@[expose] public section

open Lean (Json FromJson fromJson?)

namespace Togepi.Decode

def located (field : String) (result : Except String α) : Except String α :=
  match result with
  | .ok value => .ok value
  | .error message => .error s!"{field}: {message}"

def required [FromJson α] (json : Json) (field : String) : Except String α :=
  match json.getObjVal? field with
  | .ok value => located field (fromJson? value)
  | .error _ => .error s!"{field} is missing"

def optional [FromJson α] (json : Json) (field : String) : Except String (Option α) :=
  match json.getObjValD field with
  | .null => pure none
  | value => some <$> located field (fromJson? value)

def withDefault [FromJson α] (json : Json) (field : String) (empty : α) : Except String α :=
  (·.getD empty) <$> optional json field

def like [FromJson α] (_ : α) (json : Json) : Except String α := fromJson? json

def named [FromJson β] (key : String) (json : Json) (field : String) : Except String (KeyMap β) :=
  located field (KeyMap.ofNamedList key (json.getObjValD field))

end Togepi.Decode

namespace Togepi

structure Retained where
  gvk : GVK
  version : String
  normalize : Json → Except String Json

end Togepi
