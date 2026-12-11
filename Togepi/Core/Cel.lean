module

public import Togepi.Core.KeyMap
public import Togepi.Core.Regex

@[expose] public section

namespace Togepi

class Validations {N : Type} (α : N → Type) where
  violations {ns : N} : String → α ns → List String

instance (priority := low) {α : N → Type} : Validations α := ⟨fun _ _ => []⟩

class Transitions {N : Type} (α : N → Type) where
  violations {ns : N} : String → Lean.Json → α ns → List String
  prune : Option (Lean.Json → Except String Lean.Json) := none

instance (priority := low) {α : N → Type} : Transitions α := ⟨fun _ _ _ => [], none⟩

class Origin {N : Type} (α : N → Type) where
  version : Option String

instance (priority := low) {α : N → Type} : Origin α := ⟨none⟩

namespace Cel

def and : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def all (values : List α) (test : α → Option Bool) : Option Bool := values.foldr (and <| test ·) (some true)

def any (values : List α) (test : α → Option Bool) : Option Bool := values.foldr (or <| test ·) (some false)

def map2 (f : α → β → γ) (first : Option α) (second : Option β) : Option γ := do pure (f (← first) (← second))

def divide (numerator denominator : Option Int) : Option Int := do
  let denominator ← denominator
  if denominator == 0 then none else pure ((← numerator).tdiv denominator)

def remainder (numerator denominator : Option Int) : Option Int := do
  let denominator ← denominator
  if denominator == 0 then none else pure ((← numerator).tmod denominator)

def present (values : List α) : Option (List α) := if values.isEmpty then none else some values

def startsWith (text part : String) : Bool := text.startsWith part

def endsWith (text part : String) : Bool := text.endsWith part

def contains (text part : String) : Bool := part.isEmpty || (text.splitOn part).length > 1

def lowerAscii (text : String) : String := text.map Char.toLower

def upperAscii (text : String) : String := text.map Char.toUpper

def utf8Size (text : String) : Int := (text.toList.map fun c => (c.utf8Size : Int)).sum

def filter (values : List α) (test : α → Option Bool) : Option (List α) :=
  values.foldr (fun value kept => do if ← test value then pure (value :: (← kept)) else kept) (some [])

def existsOne (values : List α) (test : α → Option Bool) : Option Bool := do
  let results ← values.mapM test
  pure (results.count true == 1)

def digit (c : Char) : Option Nat := if c.isDigit then some (c.toNat - '0'.toNat) else none

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def number (base : Nat) (value : Char → Option Nat) (digits : List Char) : Option Nat :=
  if digits.isEmpty then none else digits.foldlM (fun total c => (total * base + ·) <$> value c) 0

def ipv4Octet (part : List Char) : Bool :=
  match number 10 digit part with
  | some n => n ≤ 255 && part.length ≤ 3 && (part.length == 1 || part.head? != some '0')
  | none => false

def isIPv4 (chars : List Char) : Bool :=
  let parts := chars.splitOn '.'
  parts.length == 4 && parts.all ipv4Octet

def ipv6Groups (chars : List Char) (last : Bool) : Option (List Nat) :=
  if chars.isEmpty then some [] else
  let parts := chars.splitOn ':'
  parts.zipIdx.foldr (fun (part, index) rest => do
    let rest ← rest
    if last && index + 1 == parts.length && part.contains '.' then
      guard (isIPv4 part)
      let octets ← (part.splitOn '.').mapM (number 10 digit)
      let octet (i : Nat) := octets.getD i 0
      pure ([octet 0 * 256 + octet 1, octet 2 * 256 + octet 3] ++ rest)
    else
      guard (part.length ≤ 4)
      pure ((← number 16 hexDigit part) :: rest)) (some [])

def ellipsis : List Char → Option (List Char × List Char)
  | [] | [_] => none
  | ':' :: ':' :: rest => some ([], rest)
  | c :: rest => (ellipsis rest).map fun (before, after) => (c :: before, after)

def ipv6 (chars : List Char) : Option (List Nat) := do
  guard (!chars.contains '%')
  match ellipsis chars with
  | none =>
    let groups ← ipv6Groups chars true
    guard (groups.length == 8)
    pure groups
  | some (before, after) =>
    guard ((ellipsis after).isNone)
    let left ← ipv6Groups before false
    let right ← ipv6Groups after true
    guard (left.length + right.length < 8)
    pure (left ++ List.replicate (8 - left.length - right.length) 0 ++ right)

def isIP (text : String) : Bool :=
  let chars := text.toList
  isIPv4 chars || match ipv6 chars with
    | some groups => groups.take 6 != [0, 0, 0, 0, 0, 0xffff]
    | none => false

def durationUnit : List Char → Option Nat
  | ['n', 's'] => some 1
  | ['u', 's'] | ['µ', 's'] | ['μ', 's'] => some 1000
  | ['m', 's'] => some 1000000
  | ['s'] => some 1000000000
  | ['m'] => some 60000000000
  | ['h'] => some 3600000000000
  | _ => none

structure DurationParse where
  total : Nat := 0
  whole : Nat := 0
  fraction : Nat := 0
  scale : Nat := 1
  digits : Bool := false
  inFraction : Bool := false
  unit : List Char := []
  valid : Bool := true

def DurationParse.finish (state : DurationParse) : DurationParse :=
  match durationUnit state.unit.reverse with
  | some unit =>
    { total := state.total + state.whole * unit + state.fraction * unit / state.scale, valid := state.valid && state.digits }
  | none => { valid := false }

def DurationParse.step (state : DurationParse) (c : Char) : DurationParse :=
  if !state.valid then state
  else match digit c with
    | some d =>
      let state := if state.unit.isEmpty then state else state.finish
      if state.inFraction then { state with fraction := state.fraction * 10 + d, scale := state.scale * 10, digits := true }
      else { state with whole := state.whole * 10 + d, digits := true }
    | none =>
      if c == '.' then
        if state.inFraction || !state.unit.isEmpty then { valid := false } else { state with inFraction := true }
      else if state.digits then { state with unit := c :: state.unit }
      else { valid := false }

def parseDuration (text : String) : Option Int :=
  let (negative, chars) := match text.toList with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | chars => (false, chars)
  if chars == ['0'] then some 0 else
  let state := (chars.foldl DurationParse.step {}).finish
  if state.valid && !chars.isEmpty then some (if negative then -(state.total : Int) else state.total) else none

def alphanumeric (c : Char) : Bool := c.isAlphanum

def lowerAlphanumeric (c : Char) : Bool := c.isLower || c.isDigit

def dashed (inner : Char → Bool) (first last : Char → Bool) (chars : List Char) : Bool :=
  match chars.head?, chars.getLast? with
  | some head, some tail => first head && last tail && chars.all inner
  | _, _ => false

def dns1123Label (text : String) : Bool :=
  text.length ≤ 63 && dashed (fun c => lowerAlphanumeric c || c == '-') lowerAlphanumeric lowerAlphanumeric text.toList

def dns1123Subdomain (text : String) : Bool :=
  text.length ≤ 253 &&
    (text.toList.splitOn '.').all (dashed (fun c => lowerAlphanumeric c || c == '-') lowerAlphanumeric lowerAlphanumeric)

def dns1035Label (text : String) : Bool :=
  text.length ≤ 63 && dashed (fun c => lowerAlphanumeric c || c == '-') Char.isLower lowerAlphanumeric text.toList

def qualifiedNamePart (chars : List Char) : Bool :=
  chars.length ≤ 63 && dashed (fun c => alphanumeric c || c == '-' || c == '_' || c == '.') alphanumeric alphanumeric chars

def qualifiedName (text : String) : Bool :=
  match text.toList.splitOn '/' with
  | [name] => qualifiedNamePart name
  | [domain, name] => !domain.isEmpty && dns1123Subdomain (String.ofList domain) && qualifiedNamePart name
  | _ => false

def labelValue (text : String) : Bool := text.isEmpty || qualifiedNamePart text.toList

def check (rule : Option Bool) (message : String) : List String := if rule == some true then [] else [message]

def paired (old new : Option α) (transitions : α → α → List String) : List String :=
  match old, new with
  | some old, some new => transitions old new
  | _, _ => []

def matched (old new : KeyMap α) (transitions : α → α → List String) : List String :=
  new.entries.flatMap fun (key, value) => match old.entries.lookup key with
    | some previous => transitions previous value
    | none => []

end Cel
end Togepi
