module

public import Togepi.K8s.Core.V1.PodTemplate

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure Deployment (L : Type) [Keys L] (ports : List String) (ns : Namespace) extends PodTemplate L ports ns where
  replicas : Nat := 1
  noClaimTemplates : spec.claimTemplateNames = [] := by
    names_absent "volume claim templates can only be used in a StatefulSet"
  singleReplicaClaims : spec.exclusiveClaims.filter (fun _ => 1 < replicas) = [] := by
    names_absent "ReadWriteOnce claims can't be mounted by more than one replica"

instance [Keys L] : Kind (Deployment L ports) := ⟨⟨"apps", "v1", "Deployment"⟩⟩
instance [Keys L] : Readiness (Deployment L ports) := ⟨some .rollout⟩
instance [Keys L] : Workload (Deployment L ports) ports := ⟨(·.podSelector)⟩
instance [Keys L] : PodSecurityChecks (Deployment L ports) := ⟨fun w => w.spec.security.violations⟩
instance [Keys L] : Validations (Deployment L ports) := ⟨fun _ w => w.spec.problems⟩
instance [Keys L] : ExclusiveClaims (Deployment L ports) where
  exclusiveClaims := fun {ns} d => PersistentVolumeClaim.ids ns d.spec.exclusiveClaims
  uses := (Container.uses ·.spec.containers)

instance [Keys L] : ToJson (Deployment L ports ns) where
  toJson d := Json.mkObj [("spec", Json.mkObj <| ("replicas", toJson d.replicas) :: d.fields)]

end Togepi
