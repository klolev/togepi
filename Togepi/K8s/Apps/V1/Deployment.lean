module

public import Togepi.K8s.Core.V1.PodTemplate

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure RollingUpdate where
  maxSurge : Option IntOrString := none
  maxUnavailable : Option IntOrString := none

inductive DeploymentStrategy
  | rollingUpdate (update : RollingUpdate := {})
  | recreate

def DeploymentStrategy.overlaps : DeploymentStrategy → Bool
  | .recreate => false
  | .rollingUpdate { maxSurge := some (.int 0), .. } => false
  | .rollingUpdate { maxSurge := some (.string "0%"), .. } => false
  | .rollingUpdate _ => true

instance : ToJson DeploymentStrategy where
  toJson
    | .recreate => Json.mkObj [("type", "Recreate")]
    | .rollingUpdate update => Json.mkObj [("type", "RollingUpdate"),
        ("rollingUpdate", compactObject [("maxSurge", toJson update.maxSurge), ("maxUnavailable", toJson update.maxUnavailable)])]

structure Deployment (L : Type) [Keys L] (ports : List String) (ns : Namespace) extends PodTemplate L ports ns where
  replicas : Nat := 1
  strategy : DeploymentStrategy := .rollingUpdate
  noClaimTemplates : spec.claimTemplateNames = [] := by
    names_absent "volume claim templates can only be used in a StatefulSet"
  singleReplicaClaims : spec.exclusiveClaims.filter (fun _ => 1 < replicas) = [] := by
    names_absent "ReadWriteOnce claims can't be mounted by more than one replica"
  exclusiveRollout : spec.exclusiveClaims.filter (fun _ => strategy.overlaps) = [] := by
    names_absent "ReadWriteOnce claims can't be mounted by the old and new pods of a rolling update: use strategy := .recreate, or a maxSurge of 0"

instance [Keys L] : Kind (Deployment L ports) := ⟨⟨"apps", "v1", "Deployment"⟩⟩
instance [Keys L] : Readiness (Deployment L ports) := ⟨some .rollout⟩
instance [Keys L] : Workload (Deployment L ports) ports := ⟨(·.podSelector)⟩
instance [Keys L] : PodSecurityChecks (Deployment L ports) := ⟨fun w => w.spec.security.violations⟩
instance [Keys L] : Validations (Deployment L ports) := ⟨fun _ w => w.spec.problems⟩
instance [Keys L] : ExclusiveClaims (Deployment L ports) where
  exclusiveClaims := fun {ns} d => PersistentVolumeClaim.ids ns d.spec.exclusiveClaims
  uses := (Container.uses ·.spec.containers)

instance [Keys L] : ToJson (Deployment L ports ns) where
  toJson d :=
    let strategy := match d.strategy with
      | .rollingUpdate { maxSurge := none, maxUnavailable := none } => []
      | strategy => [("strategy", toJson strategy)]
    Json.mkObj [("spec", Json.mkObj <| ("replicas", toJson d.replicas) :: strategy ++ d.fields)]

end Togepi
