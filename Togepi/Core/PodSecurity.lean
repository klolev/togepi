module

public import Togepi.Core.KeyMap

@[expose] public section

namespace Togepi

inductive PodSecurity.Level
  | privileged
  | baseline
  | restricted
  deriving DecidableEq, Repr

def PodSecurity.Level.rank : PodSecurity.Level → Nat
  | .privileged => 0
  | .baseline => 1
  | .restricted => 2

def PodSecurity.Level.name : PodSecurity.Level → String
  | .privileged => "privileged"
  | .baseline => "baseline"
  | .restricted => "restricted"

structure PodSecurity where
  enforce : PodSecurity.Level
  warn : Option PodSecurity.Level := none
  audit : Option PodSecurity.Level := none
  deriving DecidableEq, Repr

def PodSecurity.labels (security : PodSecurity) : StringMap :=
  ({ "pod-security.kubernetes.io/enforce" := security.enforce.name,
     "pod-security.kubernetes.io/warn" := (security.warn.map (·.name)).getD "",
     "pod-security.kubernetes.io/audit" := (security.audit.map (·.name)).getD "" } : StringMap).filter fun _ v => v != ""

def KeyMap.union (first second : KeyMap β) : KeyMap β :=
  let rest := second.filter fun k _ => !first.keys.contains k
  ⟨first.entries ++ rest.entries, by
    rw [List.map_append, List.nodup_append]
    refine ⟨first.unique, rest.unique, ?_⟩
    intro a ha b hb equal
    subst equal
    simp only [rest, KeyMap.filter, List.mem_map, List.mem_filter] at hb
    obtain ⟨⟨k, v⟩, ⟨_, absent⟩, rfl⟩ := hb
    simp [KeyMap.keys, ha] at absent⟩

class PodSecurityChecks {N : Type} (α : N → Type) where
  violations {ns : N} : α ns → List (PodSecurity.Level × String)

instance (priority := low) {α : N → Type} : PodSecurityChecks α := ⟨fun _ => []⟩

end Togepi
