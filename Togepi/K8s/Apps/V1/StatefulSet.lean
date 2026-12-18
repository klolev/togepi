module

public import Togepi.K8s.Core.V1.PodTemplate

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure StatefulSet (L : Type) [Keys L] (ports : List String) (ns : Namespace) extends PodTemplate L ports ns where
  replicas : Nat := 1
  serviceName : String
  volumeClaimTemplates : KeyMap ClaimSpec := {}
  declaredClaimTemplates : spec.claimTemplateNames.filter (!volumeClaimTemplates.keys.contains ·) = [] := by
    names_absent "volume claim templates not declared on the StatefulSet"
  singleReplicaClaims : spec.exclusiveClaims.filter (fun _ => 1 < replicas) = [] := by
    names_absent "ReadWriteOnce claims can't be mounted by more than one replica; use volumeClaimTemplates"

instance [Keys L] : Kind (StatefulSet L ports) := ⟨⟨"apps", "v1", "StatefulSet"⟩⟩
instance [Keys L] : Readiness (StatefulSet L ports) := ⟨some .rollout⟩
instance [Keys L] : Workload (StatefulSet L ports) ports := ⟨(·.podSelector)⟩
instance [Keys L] : PodSecurityChecks (StatefulSet L ports) := ⟨fun w => w.spec.security.violations⟩
instance [Keys L] : Validations (StatefulSet L ports) := ⟨fun _ w => w.spec.problems ++
  w.volumeClaimTemplates.entries.flatMap fun (name, claim) => Quantity.problems s!"volume claim template {name}: storage" claim.storage⟩
instance [Keys L] : ExclusiveClaims (StatefulSet L ports) where
  exclusiveClaims := fun {ns} s => PersistentVolumeClaim.ids ns s.spec.exclusiveClaims
  uses := (Container.uses ·.spec.containers)

instance [Keys L] : ToJson (StatefulSet L ports ns) where
  toJson s := Json.mkObj [("spec", Json.mkObj <|
    [("replicas", toJson s.replicas), ("serviceName", toJson s.serviceName)] ++ s.fields
    ++ (if s.volumeClaimTemplates.entries.isEmpty then [] else
      [("volumeClaimTemplates", toJson <| s.volumeClaimTemplates.entries.map fun (name, claim) =>
        Json.mkObj [("metadata", Json.mkObj [("name", toJson name)]), ("spec", toJson claim)])]))]

end Togepi
