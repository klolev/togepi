module

@[expose] public section

namespace Togepi

structure SemVer where
  major : Nat
  minor : Nat
  patch : Nat
  prerelease : List String := []
  deriving DecidableEq, Repr

def withoutV (text : String) : String :=
  if text.startsWith "v" || text.startsWith "V" then (text.drop 1).toString else text

def validIdentifier (identifier : String) : Bool :=
  !identifier.isEmpty && identifier.toList.all fun c => c.isAlphanum || c == '-'

def SemVer.parse? (text : String) : Option SemVer := do
  let text := ((withoutV text).splitOn "+").headD ""
  let (core, prerelease) := match text.splitOn "-" with
    | core :: rest => (core, "-".intercalate rest)
    | [] => ("", "")
  let [major, minor, patch] := core.splitOn "." | none
  let prerelease := if prerelease.isEmpty && !text.contains '-' then [] else prerelease.splitOn "."
  guard (prerelease.all validIdentifier)
  return ⟨← major.toNat?, ← minor.toNat?, ← patch.toNat?, prerelease⟩

def compareIdentifiers : List String → List String → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
    let order := match a.toNat?, b.toNat? with
      | some a, some b => compare a b
      | some _, none => .lt
      | none, some _ => .gt
      | none, none => compare a b
    order.then (compareIdentifiers as bs)

def SemVer.compare (a b : SemVer) : Ordering :=
  let prerelease := match a.prerelease, b.prerelease with
    | [], [] => .eq
    | [], _ => .gt
    | _, [] => .lt
    | a, b => compareIdentifiers a b
  (Ord.compare a.major b.major).then (Ord.compare a.minor b.minor) |>.then (Ord.compare a.patch b.patch) |>.then prerelease

instance : Ord SemVer := ⟨SemVer.compare⟩

inductive Comparison
  | eq | ne | gt | ge | lt | le
  deriving DecidableEq, Repr

def Comparison.holds (comparison : Comparison) (version bound : SemVer) : Bool :=
  let order := version.compare bound
  match comparison with
  | .eq => order == .eq
  | .ne => order != .eq
  | .gt => order == .gt
  | .ge => order != .lt
  | .lt => order == .lt
  | .le => order != .gt

structure Partial where
  major : Option Nat
  minor : Option Nat
  patch : Option Nat
  prerelease : List String

def Partial.parse? (text : String) : Option Partial := do
  let text := ((withoutV text).splitOn "+").headD ""
  let (core, prerelease) := match text.splitOn "-" with
    | core :: rest => (core, "-".intercalate rest)
    | [] => ("", "")
  let prerelease := if text.contains '-' then prerelease.splitOn "." else []
  guard (prerelease.all validIdentifier)
  let part (text : String) : Option (Option Nat) :=
    if ["x", "X", "*"].contains text then some none else text.toNat?.map some
  let parts ← (core.splitOn ".").mapM part
  guard (parts.length ≤ 3 && !core.isEmpty)
  let parts := parts ++ List.replicate (3 - parts.length) none
  guard (parts.dropWhile Option.isSome |>.all Option.isNone)
  guard (prerelease.isEmpty || parts.all Option.isSome)
  return ⟨parts[0]!, parts[1]!, parts[2]!, prerelease⟩

def Partial.floor (p : Partial) : SemVer := ⟨p.major.getD 0, p.minor.getD 0, p.patch.getD 0, p.prerelease⟩

def Partial.isFull (p : Partial) : Bool := p.patch.isSome

def Partial.next (p : Partial) : Option SemVer :=
  match p.major, p.minor with
  | none, _ => none
  | some major, none => some ⟨major + 1, 0, 0, []⟩
  | some major, some minor => some ⟨major, minor + 1, 0, []⟩

structure Group where
  comparisons : List (Comparison × SemVer)
  prereleases : Bool

def Group.matches (group : Group) (version : SemVer) : Bool :=
  (version.prerelease.isEmpty || group.prereleases)
    && group.comparisons.all fun (comparison, bound) => comparison.holds version bound

def range (floor : SemVer) (ceiling : Option SemVer) : List (Comparison × SemVer) :=
  (Comparison.ge, floor) :: (ceiling.map (Comparison.lt, ·)).toList

def caretCeiling (p : Partial) : Option SemVer :=
  match p.major, p.minor, p.patch with
  | none, _, _ => none
  | some 0, some 0, some patch => some ⟨0, 0, patch + 1, []⟩
  | some 0, some minor, _ => some ⟨0, minor + 1, 0, []⟩
  | some major, _, _ => some ⟨major + 1, 0, 0, []⟩

def term? (text : String) : Option (List (Comparison × SemVer) × Bool) := do
  let operators := ["!=", ">=", "<=", "=", ">", "<", "~", "^"]
  let operator := (operators.find? fun operator => text.startsWith operator).getD ""
  let p ← Partial.parse? (text.drop operator.length).toString
  let prerelease := !p.prerelease.isEmpty
  let comparisons ← match operator with
    | "" | "=" => if p.isFull then some [(.eq, p.floor)] else some (range p.floor p.next)
    | "!=" => if p.isFull then some [(.ne, p.floor)] else none
    | ">" => if p.isFull then some [(.gt, p.floor)] else match p.next with
      | some next => some [(.ge, next)]
      | none => some [(.lt, ⟨0, 0, 0, []⟩)]
    | ">=" => some [(.ge, p.floor)]
    | "<" => some [(.lt, p.floor)]
    | "<=" => if p.isFull then some [(.le, p.floor)] else some ((p.next.map (Comparison.lt, ·)).toList)
    | "~" => some (range p.floor (if p.minor.isNone then p.next else (Partial.next { p with patch := none })))
    | "^" => some (range p.floor (caretCeiling p))
    | _ => none
  return (comparisons, prerelease)

def joinOperators : List String → List String
  | operator :: version :: rest =>
    if ["!=", ">=", "<=", "=", ">", "<", "~", "^"].contains operator then (operator ++ version) :: joinOperators rest
    else operator :: joinOperators (version :: rest)
  | rest => rest

def Group.parse? (text : String) : Option Group := do
  let words := joinOperators ((text.replace "," " ").splitOn " " |>.filter (!·.isEmpty))
  guard !words.isEmpty
  let terms ← words.mapM term?
  return ⟨terms.flatMap (·.1), terms.any (·.2)⟩

structure Constraint where
  groups : List Group

def Constraint.parse? (text : String) : Option Constraint :=
  if text == "latest" then some ⟨[⟨[], false⟩]⟩ else
  (text.splitOn "||").mapM Group.parse? |>.map (⟨·⟩)

def Constraint.matches (c : Constraint) (version : SemVer) : Bool := c.groups.any (·.matches version)

inductive Requirement
  | exact (version : String)
  | range (constraint : Constraint)

def Requirement.parse? (text : String) : Option Requirement :=
  let bare := withoutV text
  if (SemVer.parse? text).isSome then some (.exact text)
  else if text == "latest" || text.toList.any ("~^<>=!*| ,".contains ·)
      || (!bare.isEmpty && bare.toList.all fun c => c.isDigit || c == '.' || c == 'x' || c == 'X') then
    (Constraint.parse? text).map .range
  else if text.isEmpty then none
  else some (.exact text)

def Requirement.isRange : Requirement → Bool
  | .range _ => true
  | .exact _ => false

def Requirement.best (requirement : Requirement) (versions : List String) : Option String :=
  match requirement with
  | .exact version => versions.find? (withoutV · == withoutV version)
  | .range c =>
    let candidates := versions.filterMap fun text => (SemVer.parse? text).filter (c.matches ·) |>.map (·, text)
    (candidates.foldl (init := none) fun best (version, text) => match best with
      | some (top, _) => if version.compare top == .gt then some (version, text) else best
      | none => some (version, text)).map (·.2)

end Togepi
