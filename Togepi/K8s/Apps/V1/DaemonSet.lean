module

public import Togepi.K8s.Core.V1.PodTemplate

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure DaemonSet (L : Type) [Keys L] (ports : List String) (ns : Namespace) extends PodTemplate L ports ns where
  noClaimTemplates : spec.claimTemplateNames = [] := by
    names_absent "volume claim templates can only be used in a StatefulSet"
  noExclusiveClaims : spec.exclusiveClaims = [] := by
    names_absent "a DaemonSet runs on every node, so it can't mount ReadWriteOnce claims"

instance [Keys L] : Kind (DaemonSet L ports) := ⟨⟨"apps", "v1", "DaemonSet"⟩⟩
instance [Keys L] : Readiness (DaemonSet L ports) := ⟨some .rollout⟩
instance [Keys L] : Workload (DaemonSet L ports) ports := ⟨(·.podSelector)⟩
instance [Keys L] : PodSecurityChecks (DaemonSet L ports) := ⟨fun w => w.spec.security.violations⟩
instance [Keys L] : Validations (DaemonSet L ports) := ⟨fun _ w => w.spec.problems⟩
instance [Keys L] : ExclusiveClaims (DaemonSet L ports) where
  exclusiveClaims := fun {ns} d => PersistentVolumeClaim.ids ns d.spec.exclusiveClaims
  uses := (Container.uses ·.spec.containers)

instance [Keys L] : ToJson (DaemonSet L ports ns) where
  toJson d := Json.mkObj [("spec", Json.mkObj d.fields)]

end Togepi
