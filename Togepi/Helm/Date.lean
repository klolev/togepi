module

public import Togepi.Helm.Value

@[expose] public section

namespace Togepi.Helm

def civil (days : Int) : Int × Nat × Nat :=
  let shifted := days + 719468
  let era := shifted.fdiv 146097
  let day := (shifted - era * 146097).toNat
  let year := (day - day / 1460 + day / 36524 - day / 146096) / 365
  let rest := day - (365 * year + year / 4 - year / 100)
  let month := (5 * rest + 2) / 153
  let calendar := if month < 10 then month + 3 else month - 9
  (year + era * 400 + (if calendar ≤ 2 then 1 else 0), calendar, rest - (153 * month + 2) / 5 + 1)

def daysTo (year : Int) (month day : Nat) : Int :=
  let year := if month ≤ 2 then year - 1 else year
  let era := year.fdiv 400
  let within := (year - era * 400).toNat
  let rest := (153 * (if month > 2 then month - 3 else month + 9) + 2) / 5 + day - 1
  era * 146097 + (within * 365 + within / 4 - within / 100 + rest : Nat) - 719468

def twoDigits (value : Nat) : String := if value < 10 then s!"0{value}" else toString value

def months : List String :=
  ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]

def weekdays : List String := ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]

def dateText (layout : String) (seconds : Int) : String :=
  let days := seconds.fdiv 86400
  let second := (seconds - days * 86400).toNat
  let (year, month, day) := civil days
  let (hour, minute, second) := (second / 3600, second / 60 % 60, second % 60)
  let twelve := if hour % 12 == 0 then 12 else hour % 12
  let monthName := months.getD (month - 1) ""
  let weekday := weekdays.getD ((days + 4).fmod 7).toNat ""
  let fullYear := zeros (4 - (toString year).length) ++ toString year
  let parts := [
    ("January", monthName), ("Jan", (monthName.take 3).toString), ("Monday", weekday), ("Mon", (weekday.take 3).toString), ("MST", "UTC"),
    ("2006", fullYear), ("-07:00", "+00:00"), ("-0700", "+0000"), ("-07", "+00"), ("Z07:00", "Z"), ("Z0700", "Z"),
    ("01", twoDigits month), ("02", twoDigits day), ("03", twoDigits twelve), ("04", twoDigits minute), ("05", twoDigits second),
    ("06", twoDigits (year.fmod 100).toNat), ("15", twoDigits hour), ("PM", if hour < 12 then "AM" else "PM"),
    ("pm", if hour < 12 then "am" else "pm"), ("_2", if day < 10 then s!" {day}" else toString day),
    ("1", toString month), ("2", toString day), ("3", toString twelve), ("4", toString minute), ("5", toString second)]
  let parts := parts.map fun (token, value) => (token.toList, value.toList)
  String.ofList (go parts layout.toList layout.length)
where
  go (parts : List (List Char × List Char)) (layout : List Char) : Nat → List Char
    | 0 => []
    | fuel + 1 => match layout with
      | [] => []
      | char :: rest => match parts.find? (·.1.isPrefixOf layout) with
        | some (token, value) => value ++ go parts (layout.drop token.length) fuel
        | none => char :: go parts rest fuel

def timeLayout : String := "2006-01-02 15:04:05 -0700 MST"

def time (seconds : Int) : Value := .text (dateText timeLayout seconds)

def time? (value : Value) : Option Int := do
  let .text text := value | none
  let [date, clock, "+0000", "UTC"] := text.splitOn " " | none
  let [year, month, day] ← (date.splitOn "-").mapM (·.toNat?) | none
  let [hour, minute, second] ← (clock.splitOn ":").mapM (·.toNat?) | none
  return daysTo (year : Nat) month day * 86400 + (hour * 3600 + minute * 60 + second : Nat)

def units : List (String × Nat) :=
  [("ns", 1), ("us", 1000), ("µs", 1000), ("μs", 1000), ("ms", 1000000), ("s", 1000000000), ("m", 60000000000), ("h", 3600000000000)]

def duration? (text : String) : Option Int :=
  let (negative, unsigned) := match text.toList with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | rest => (false, rest)
  let total := if unsigned == ['0'] then some 0 else if unsigned.isEmpty then none else go unsigned unsigned.length 0
  total.map fun (total : Nat) => if negative then -(total : Int) else total
where
  go (text : List Char) (fuel total : Nat) : Option Nat :=
    match fuel, text with
    | _, [] => some total
    | 0, _ => none
    | fuel + 1, text => do
      let amount := text.takeWhile fun c => c.isDigit || c == '.'
      let rest := text.drop amount.length
      let unit := String.ofList (rest.takeWhile fun c => !c.isDigit && c != '.')
      let digits := amount.filter (· != '.')
      if digits.isEmpty || amount.length > digits.length + 1 then none
      let size ← units.lookup unit
      let decimals := (amount.dropWhile (· != '.')).length - 1
      go (rest.drop unit.length) fuel (total + (String.ofList digits).toNat! * size / 10 ^ decimals)

end Togepi.Helm
