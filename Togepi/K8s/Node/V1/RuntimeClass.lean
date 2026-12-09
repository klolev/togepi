module

public import Togepi.Core

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure RuntimeClass (_ : Unit) where
  handler : String
  overhead : StringMap := {}

instance : Kind RuntimeClass := ⟨⟨"node.k8s.io", "v1", "RuntimeClass"⟩⟩

instance : ToJson (RuntimeClass ()) where
  toJson r := compactObject
    [ ("handler", toJson r.handler)
    , ("overhead", if r.overhead.entries.isEmpty then .null else Json.mkObj [("podFixed", r.overhead.toJsonWith toJson)]) ]

end Togepi
