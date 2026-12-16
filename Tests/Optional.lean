import Togepi
open Lean (Json toJson)

namespace Tests.Optional

inductive Mode | yes | no
  deriving DecidableEq

structure Inner where
  cidr : Option String := none
  size : Nat := 1
  deriving DecidableEq

structure Spec where
  mode : Option Mode := none
  count : Option Int := none
  inner : Option Inner := none
  nested : Option (Option Mode) := none
  deriving DecidableEq

section
open Togepi

#guard ({ mode := .no, count := 3, inner := { cidr := "a" } } : Spec) ==
  { mode := some .no, count := some 3, inner := some { cidr := some "a" } }
#guard ({ inner := {} } : Spec).inner == some { cidr := none, size := 1 }
#guard ({ count := some (-2) } : Spec).count == some (-2)
#guard ((.none : Option Nat), (.some 3 : Option Nat), (Option.none : Option Mode)) == (none, some 3, none)
#guard ({ mode := .none } : Spec).mode == none
#guard ((5 : Option IntOrString).map fun | .int n => n | .string _ => 0) == some 5

/--
error: Unknown constant `Option.maybe`

Note: Inferred this name from the expected resulting type of `.maybe`:
  Option Mode
-/
#guard_msgs in
example : Option Mode := .maybe

structure Deep where
  spec : Option Spec := none
  name : String := "deep"
  deriving DecidableEq

#guard ({ spec.inner.cidr := "a", spec.count := 2 } : Deep) ==
  { spec := some { inner := some { cidr := some "a" }, count := some 2 } }
#guard ({ ({} : Deep) with name := "updated" } : Deep).name == "updated"

structure Listed where
  items : Option (List Inner) := none
  keyed : Option (KeyMap String) := none
  scalar : Option Scalar := none
  inner : Option Listed := none

def listed : Listed := { items := [{ cidr := "a" }], keyed := { "a" := "b" }, scalar := true, inner.items := [], inner.scalar := 0.5 }

#guard listed.items == some [{ cidr := some "a" }]
#guard (listed.inner.bind (·.items)) == some []
#guard toJson listed.scalar == true && (listed.inner.bind (·.scalar)).map (toJson · |>.compress) == some "0.5"
#guard match [1, 2] with | [first, _] => first == 1 | _ => false

end

/--
error: Unknown constant `Option.no`

Note: Inferred this name from the expected resulting type of `.no`:
  Option Mode
-/
#guard_msgs in
example : Spec := { mode := .no }

/--
error: failed to synthesize instance of type class
  OfNat (Option Int) 3
numerals are polymorphic in Lean, but the numeral `3` cannot be used in a context where the expected type is
  Option Int
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Spec := { count := 3 }

/--
error: invalid {...} notation, structure type expected
  Option Inner
-/
#guard_msgs in
example : Spec := { inner.cidr := "a" }

end Tests.Optional
