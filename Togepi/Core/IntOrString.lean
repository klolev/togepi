module

public import Lean.Data.Json

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

inductive IntOrString
  | int (value : Int)
  | string (value : String)

instance : OfNat IntOrString n := ⟨.int n⟩
instance : Coe String IntOrString := ⟨.string⟩

instance : ToJson IntOrString where
  toJson
    | .int value => toJson value
    | .string value => toJson value

end Togepi
