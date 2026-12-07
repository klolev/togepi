import Scaffold.Web
open Togepi

namespace Scaffold

def prod : Manifest := { bundle := Web.app "prod" }

end Scaffold
