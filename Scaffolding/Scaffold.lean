import Scaffold.Web
open Togepi

namespace Scaffold

def prod : Manifest := { bundle := ⟨[Namespace.object "prod"]⟩ ++ Web.app "prod" }

end Scaffold
