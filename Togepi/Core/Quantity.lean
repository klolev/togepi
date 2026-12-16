module

public import Togepi.Core.IntOrString

@[expose] public section

namespace Togepi.Quantity

def suffixes : List String := ["", "n", "u", "m", "k", "M", "G", "T", "P", "E", "Ki", "Mi", "Gi", "Ti", "Pi", "Ei"]

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def unsigned : List Char → List Char
  | '+' :: rest | '-' :: rest => rest
  | text => text

def isExponent : List Char → Bool
  | 'e' :: rest | 'E' :: rest => !(unsigned rest).isEmpty && (unsigned rest).all digit
  | _ => false

def valid (text : String) : Bool :=
  let trimmed := ((text.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse
  let number := unsigned trimmed
  let whole := number.takeWhile digit
  let rest := number.dropWhile digit
  let (fraction, rest) := match rest with
    | '.' :: rest => (rest.takeWhile digit, rest.dropWhile digit)
    | rest => ([], rest)
  !(whole ++ fraction).isEmpty && (suffixes.any (·.toList == rest) || isExponent rest)

def problems (path text : String) : List String :=
  if valid text then [] else [s!"{path} should be a quantity like 100m or 1Gi, not \"{text}\""]

end Togepi.Quantity

namespace Togepi

def IntOrString.quantityProblems (path : String) : IntOrString → List String
  | .int _ => []
  | .string text => Quantity.problems path text

end Togepi
