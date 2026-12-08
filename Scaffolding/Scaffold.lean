import Scaffold.Web
open Togepi

namespace Scaffold

def prod : Manifest := .of ado
  namespaced "prod" Web.app

end Scaffold
