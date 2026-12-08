import Scaffold.Web
open Togepi

namespace Scaffold

def prod : Manifest := .of do
  namespaced "prod" Web.app

end Scaffold
