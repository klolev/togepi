module

public import Togepi.K8s.Core.V1.Pod

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure Job (ns : Namespace) where
  spec : PodSpec [] ns
  deadlineSeconds : Nat := 3600
  retries : Nat := 0
  noClaimTemplates : spec.claimTemplateNames = [] := by
    names_absent "volume claim templates can only be used in a StatefulSet"

instance : Kind Job := ⟨⟨"batch", "v1", "Job"⟩⟩
instance : Readiness Job := ⟨some .complete⟩
instance : PodSecurityChecks Job := ⟨fun j => j.spec.security.violations⟩
instance : Validations Job := ⟨fun name j => j.spec.problems ++
  if name.length ≤ 63 then [] else [s!"a Job's name is copied into a label, so it can have at most 63 characters, not {name.length}"]⟩
instance : ExclusiveClaims Job where
  exclusiveClaims := fun {ns} j => PersistentVolumeClaim.ids ns j.spec.exclusiveClaims
  uses := (Container.uses ·.spec.containers)

instance : ToJson (Job ns) where
  toJson j := Json.mkObj [("spec", Json.mkObj
    [ ("backoffLimit", toJson j.retries), ("activeDeadlineSeconds", toJson j.deadlineSeconds)
    , ("template", Json.mkObj [("spec", (toJson j.spec).setObjVal! "restartPolicy" "Never")]) ])]

end Togepi
