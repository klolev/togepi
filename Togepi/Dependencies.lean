module

public import Togepi.Core.KeyMap
public import Togepi.Core.Check
public import Togepi.Semver
public import Togepi.Core.Image

@[expose] public section

namespace Togepi

structure Resolved where
  version : String
  appVersion : String

inductive Version
  | constraint (text : String)
  | follows (dependency : String) (pick : Resolved → String := (·.version))

instance : Coe String Version := ⟨.constraint⟩

def Version.isRange : Version → Bool
  | .constraint text => (Requirement.parse? text).any (·.isRange)
  | .follows .. => false

structure Release where
  name : Option String := none
  values : Lean.Json := .null
  lookup : Bool := false

inductive Source
  | helm (repository chart : String) (release : Release := {})
  | github (repository : String) (asset : Option String := none)
  | image (repository : String)
  | url (locations : Resolved → List String)

structure Dependency where
  version : Version
  source : Source
  substituteVars : Bool := false

def Dependency.followed? (d : Dependency) : Option String :=
  match d.version with
  | .follows name _ => some name
  | .constraint _ => none

def Dependencies.undeclared (entries : KeyMap Dependency) : List String :=
  (entries.entries.filterMap fun (_, d) => d.followed?.filter (!entries.keys.contains ·)).eraseDups

def Dependencies.cyclic (entries : KeyMap Dependency) : List String :=
  let next (name : String) := (entries.entries.lookup name).bind (·.followed?)
  let rec returns (start : String) : Nat → String → Bool
    | 0, _ => false
    | fuel + 1, current => match next current with
      | none => false
      | some followed => followed == start || returns start fuel followed
  entries.keys.filter fun name => returns name entries.keys.length name

def Dependencies.invalidVersions (entries : KeyMap Dependency) : List String :=
  entries.entries.filterMap fun (name, d) => match d.version with
    | .constraint text => if (Requirement.parse? text).isNone then some s!"{name} ({text})" else none
    | .follows .. => none

def Dependencies.unpinnedUrls (entries : KeyMap Dependency) : List String :=
  entries.entries.filterMap fun (name, d) => match d.source with
    | .url _ => if d.version.isRange then some name else none
    | _ => none

structure Dependencies where
  entries : KeyMap Dependency
  validVersions : Dependencies.invalidVersions entries = [] := by
    evaluated_absent "invalid version constraints"
  declared : Dependencies.undeclared entries = [] := by
    evaluated_absent "dependencies follow undeclared dependencies"
  acyclic : Dependencies.cyclic entries = [] := by
    evaluated_absent "dependency versions follow each other in a cycle"
  pinnedUrls : Dependencies.unpinnedUrls entries = [] := by
    evaluated_absent "url dependencies need an exact version or must follow another dependency"

end Togepi
