import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Bundle

def prod : Manifest := { bundle := app "web" "prod" ++ app "api" "prod" ++ ⟨[role]⟩ }

#guard (toJson prod).getArr?.toOption.map (·.size) == some 5

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
duplicate object ConfigMap prod/web-config
duplicate object Pod prod/web
-/
#guard_msgs in
example : Manifest := { bundle := app "web" "prod" ++ app "web" "prod" }

end Tests.Bundle
