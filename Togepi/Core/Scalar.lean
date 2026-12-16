module

public import Lean.Data.Json

@[expose] public section

open Lean (Json JsonNumber ToJson toJson FromJson)

namespace Togepi

inductive Scalar
  | boolean (value : Bool)
  | number (value : JsonNumber)
  | string (value : String)

instance : OfNat Scalar n := ⟨.number n⟩
instance : OfScientific Scalar := ⟨fun mantissa sign exponent => .number (OfScientific.ofScientific mantissa sign exponent)⟩
instance : Coe Bool Scalar := ⟨.boolean⟩
instance : Coe String Scalar := ⟨.string⟩

instance : ToJson Scalar where
  toJson
    | .boolean value => toJson value
    | .number value => toJson value
    | .string value => toJson value

instance : FromJson Scalar where
  fromJson?
    | .bool value => pure (.boolean value)
    | .num value => pure (.number value)
    | .str value => pure (.string value)
    | _ => .error "expected text, a number, true or false"

end Togepi
