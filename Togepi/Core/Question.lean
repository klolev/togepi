module

public import Lean.Data.Json

@[expose] public section

open Lean (Json)

namespace Togepi

structure CertificateRequest where
  commonName : String
  addresses : List String := []
  names : List String := []
  days : Int
  isAuthority : Bool := false
  key : Option String := none
  authority : Option (String × String) := none
  deriving BEq, Repr

inductive Question
  | lookup (apiVersion kind ns name : String)
  | random (bytes : Nat)
  | time
  | certificate (request : CertificateRequest)
  | privateKey (algorithm : String)
  deriving BEq, Repr

inductive Stop
  | failed (message : String)
  | asks (question : Question)

instance : ToString Stop where
  toString
    | .failed message => message
    | .asks question => s!"unanswered: {reprStr question}"

instance : Inhabited Stop := ⟨.failed ""⟩

def Stop.within (wrap : String → String) : Stop → Stop
  | .failed message => .failed (wrap message)
  | question => question

instance : MonadLift (Except String) (Except Stop) := ⟨(·.mapError .failed)⟩

instance : MonadExceptOf String (Except Stop) where
  throw message := .error (.failed message)
  tryCatch action handle := match action with
    | .error (.failed message) => handle message
    | result => result

end Togepi
