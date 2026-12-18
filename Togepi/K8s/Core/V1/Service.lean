module

public import Togepi.K8s.Core.V1.Selector

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

open Lean Elab Tactic Meta in
elab "port_exposed" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let_expr Membership.mem _ _ _ ports port := target | throwError "port_exposed: unexpected goal"
  let ports ← reduce ports
  let port ← reduce port
  let some names := stringLits? ports | evalTactic (← `(tactic| decide))
  if let .lit (.strVal p) := port then
    unless names.contains p do
      if names.isEmpty then throwError "port {p} is not exposed; there are no exposed ports"
      throwError "port {p} is not exposed; exposed ports: {String.intercalate ", " names}"
  let goal ← mkAppM ``Membership.mem #[ports, port]
  let mvarId ← (← getMainGoal).change goal
  replaceMainGoal [mvarId]
  evalTactic (← `(tactic| decide))

structure ServicePort (ports : List String) where
  target : String
  port : Option Nat := none
  nodePort : Option Nat := none
  exposed : target ∈ ports := by port_exposed

instance : CoeOut (Selector ports ns) ((ports : List String) × Selector ports ns) := ⟨fun s => ⟨ports, s⟩⟩

def ServicePort.entries (selector : Selector exposedPorts ns) (ports : List (ServicePort exposedPorts)) :
    List (String × Nat) :=
  ports.map fun p => (p.target, p.port.getD ((selector.portNumbers.lookup p.target).getD 0))

structure Service (ns : Namespace) where
  selector : (exposedPorts : List String) × Selector exposedPorts ns
  ports : List (ServicePort selector.1)
  distinctPorts : DistinctPorts (ServicePort.entries selector.2 ports) := by distinct_ports

instance : Kind Service := ⟨⟨"", "v1", "Service"⟩⟩

def Service.portNames (s : Service ns) : List String := s.ports.map (·.target)

instance : Validations Service := ⟨fun _ s => s.ports.filterMap fun p => p.nodePort.bind fun port =>
  if 30000 ≤ port && port ≤ 32767 then none else some s!"port {p.target}: nodePort {port} is outside 30000-32767"⟩

instance : ToJson (Service ns) where
  toJson s := Json.mkObj [("spec", compactObject
    [ ("type", if s.ports.any (·.nodePort.isSome) then toJson "NodePort" else .null)
    , ("selector", toJson s.selector.2.matchLabels)
    , ("ports", toJson <| s.ports.map fun p =>
        let containerPort := s.selector.2.portNumbers.lookup p.target
        compactObject
          [ ("name", toJson p.target)
          , ("port", toJson (p.port <|> containerPort))
          , ("targetPort", toJson p.target), ("nodePort", toJson p.nodePort) ]) ])]

end Togepi
