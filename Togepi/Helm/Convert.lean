module

public import Togepi.Helm.Value
public import Togepi.Core.YamlParse

@[expose] public section

open Lean (Json JsonNumber)

namespace Togepi.Helm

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

def object (entries : List (String × Value)) : RenderM Value := allocate (.ofList entries)

end Togepi.Helm
