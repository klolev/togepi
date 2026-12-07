import Togepi
open Togepi

namespace Tests.Semver

def versions : List String :=
  ["1.19.9", "1.20.0", "1.20.4", "1.21.0-rc.1", "1.21.0", "2.0.0", "v0.6.0-alpha.0", "v0.6.0-alpha.3", "0.6.1", "0.7.0", "0.0.3", "0.0.4", "nightly"]

def best (text : String) : Option String := (Requirement.parse? text).bind (·.best versions)

def allowed (text : String) : List String :=
  match Requirement.parse? text with
  | some (.range c) => versions.filter fun v => (SemVer.parse? v).any c.matches
  | _ => []

#guard (SemVer.parse? "v1.2.3-rc.1+build.5") == some ⟨1, 2, 3, ["rc", "1"]⟩
#guard ["1.2.3.4", "1.2", "1.2.x", "a.b.c", "1.2.3-", "1.2.3-a..b"].all (SemVer.parse? · |>.isNone)

#guard (["1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-alpha.beta", "1.0.0-beta", "1.0.0-beta.2", "1.0.0-beta.11", "1.0.0-rc.1", "1.0.0", "1.0.1"].filterMap SemVer.parse?
  |> fun vs => vs.zip vs.tail |>.all fun (a, b) => a.compare b == .lt)
#guard (do pure ((← SemVer.parse? "1.2.3+a").compare (← SemVer.parse? "v1.2.3+b"))) == some Ordering.eq

#guard best "1.20.0" == some "1.20.0"
#guard best "v1.20.0" == some "1.20.0"
#guard best "0.6.0-alpha.0" == some "v0.6.0-alpha.0"
#guard best "nightly" == some "nightly"
#guard best "1.20.5" == none

#guard allowed "~1.20" == ["1.20.0", "1.20.4"]
#guard allowed "~1.20.4" == ["1.20.4"]
#guard allowed "~1" == ["1.19.9", "1.20.0", "1.20.4", "1.21.0"]
#guard allowed "^1.20" == ["1.20.0", "1.20.4", "1.21.0"]
#guard allowed "^0.6.1" == ["0.6.1"]
#guard allowed "^0.0.3" == ["0.0.3"]
#guard allowed "1.20" == ["1.20.0", "1.20.4"]
#guard allowed "1.20.x" == ["1.20.0", "1.20.4"]
#guard allowed "1.x" == ["1.19.9", "1.20.0", "1.20.4", "1.21.0"]
#guard allowed "*" == allowed "latest"
#guard allowed ">=1.20 <2" == ["1.20.0", "1.20.4", "1.21.0"]
#guard allowed ">= 1.20, < 2" == allowed ">=1.20 <2"
#guard allowed ">1.20" == ["1.21.0", "2.0.0"]
#guard allowed ">1.20.0 <=1.21" == ["1.20.4", "1.21.0"]
#guard allowed "!=1.20.4 ~1.20" == ["1.20.0"]
#guard allowed "^0.7 || ~1.19" == ["1.19.9", "0.7.0"]
#guard allowed ">=0.6.0-alpha.0 <0.6.1" == ["v0.6.0-alpha.0", "v0.6.0-alpha.3"]

#guard best "~1.20" == some "1.20.4"
#guard best "^1" == some "1.21.0"
#guard best "latest" == some "2.0.0"
#guard best "~3" == none

#guard ["~foo", ">=", "1.2.3.4", "^1.x.2", "!=1.2", "1.2 ||", "", "~1.2.3-"].all (Requirement.parse? · |>.isNone)
#guard ["~1.20", "1.20", "latest", "*", ">=1 <2"].all fun text => (Requirement.parse? text).any (·.isRange)
#guard ["1.20.4", "v0.6.0-alpha.0", "nightly", "2024-01-15"].all fun text => (Requirement.parse? text).any (!·.isRange)

end Tests.Semver
