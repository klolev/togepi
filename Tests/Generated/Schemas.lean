import Togepi.Rendered
import Tests.Generated.Widget
open Togepi

namespace Tests.Generated

def schemas : Schemas := .load (include_str "Schemas.json") -- 17238297966659444280

def customKinds : List CustomKind := [
  Tests.Generated.V1.customWidget,
  Tests.Generated.V2beta1.customWidget]

end Tests.Generated
