module

public import Lean.Data.Json

@[expose] public section

open Lean (Json)

namespace Togepi

/-- What a platform is given to reach the live system: its entry in togepi.clusters.yaml. -/
structure Platform.Access where
  settings : Json := .null

/-- Something a manifest manages outside Kubernetes, such as the machines its clusters run on. -/
structure Platform where
  name : String
  /-- What the manifest asks of it, without secrets: plans compare it between commits. -/
  desired : Json
  /-- What `apply` would change, read from the live platform. -/
  diff : Platform.Access → IO (List String)
  /-- Brings the live platform to what the manifest asks, and returns what it did. -/
  apply : Platform.Access → IO String
  /-- The kubeconfig of a cluster it runs, once that cluster serves one. -/
  kubeconfig : Platform.Access → String → IO (Option String)

instance : Inhabited Platform := ⟨{ name := "", desired := .null, diff := fun _ => pure [], apply := fun _ => pure ""
                                    kubeconfig := fun _ _ => pure none }⟩

def Platform.duplicates (names : List String) : List String :=
  (names.filter fun name => names.count name > 1).eraseDups

end Togepi
