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

structure PodSecurity.Context where
  runAsNonRoot : Option Bool := none
  runAsUser : Option Nat := none
  seccompConfined : Option Bool := none
  appArmorConfined : Bool := true
  seLinuxAllowed : Bool := true
  hostProcess : Bool := false

structure PodSecurity.Container extends PodSecurity.Context where
  name : String
  privileged : Bool := false
  allowPrivilegeEscalation : Option Bool := none
  added : List String := []
  dropped : List String := []
  hostPorts : Bool := false
  handlerHosts : Bool := false
  defaultProcMount : Bool := true

inductive PodSecurity.VolumeKind
  | allowed
  | hostPath
  | other

structure PodSecurity.Pod extends PodSecurity.Context where
  containers : List PodSecurity.Container
  volumes : List (String × PodSecurity.VolumeKind) := []
  hostUsers : Option Bool := none
  hostNamespaces : List String := []
  sysctls : List String := []
  appArmorAnnotations : Bool := true
  windows : Bool := false

def PodSecurity.baselineCapabilities : List String :=
  [ "AUDIT_WRITE", "CHOWN", "DAC_OVERRIDE", "FOWNER", "FSETID", "KILL", "MKNOD", "NET_BIND_SERVICE", "SETFCAP", "SETGID"
  , "SETPCAP", "SETUID", "SYS_CHROOT" ]

def PodSecurity.baselineSysctls : List String :=
  [ "kernel.shm_rmid_forced", "net.ipv4.ip_local_port_range", "net.ipv4.tcp_syncookies", "net.ipv4.ping_group_range"
  , "net.ipv4.ip_unprivileged_port_start", "net.ipv4.ip_local_reserved_ports", "net.ipv4.tcp_keepalive_time"
  , "net.ipv4.tcp_fin_timeout", "net.ipv4.tcp_keepalive_intvl", "net.ipv4.tcp_keepalive_probes", "net.ipv4.tcp_rmem"
  , "net.ipv4.tcp_wmem", "net.ipv4.tcp_slow_start_after_idle", "net.ipv4.tcp_notsent_lowat" ]

abbrev PodSecurity.Violations := List (PodSecurity.Level × String)

def PodSecurity.check (level : PodSecurity.Level) (satisfied : Bool) (message : String) : PodSecurity.Violations :=
  if satisfied then [] else [(level, message)]

def PodSecurity.Context.violations (context : PodSecurity.Context) (subject : String) (ownUsers : Bool) : PodSecurity.Violations :=
  check .baseline (context.seccompConfined != some false) s!"{subject} must not use an Unconfined seccompProfile"
  ++ check .baseline context.appArmorConfined s!"{subject} must not use an Unconfined appArmorProfile"
  ++ check .baseline context.seLinuxAllowed s!"{subject} must not set these seLinuxOptions"
  ++ check .baseline (!context.hostProcess) s!"{subject} must not be a Windows hostProcess"
  ++ check .restricted (ownUsers || context.runAsUser != some 0) s!"{subject} must not set runAsUser: 0"
  ++ check .restricted (ownUsers || context.runAsNonRoot != some false) s!"{subject} must not set runAsNonRoot: false"

def PodSecurity.Container.violations (container : PodSecurity.Container) (pod : PodSecurity.Pod) : PodSecurity.Violations :=
  let subject := s!"container {container.name}"
  let ownUsers := pod.hostUsers == some false
  check .baseline (!container.privileged) s!"{subject} must not be privileged"
  ++ check .baseline (container.added.all baselineCapabilities.contains) s!"{subject} may only add capabilities allowed by baseline"
  ++ check .baseline (!container.hostPorts) s!"{subject} must not use a hostPort"
  ++ check (if ownUsers then .restricted else .baseline) container.defaultProcMount s!"{subject} must not change procMount"
  ++ check .baseline (!container.handlerHosts) s!"{subject} must not set a host in a probe or lifecycle hook"
  ++ container.toContext.violations subject ownUsers
  ++ check .restricted (pod.windows || container.allowPrivilegeEscalation == some false)
    s!"{subject} must set allowPrivilegeEscalation: false"
  ++ check .restricted (ownUsers || container.runAsNonRoot.isSome || pod.runAsNonRoot == some true)
    s!"{subject} must set runAsNonRoot: true, itself or through the pod"
  ++ check .restricted (pod.windows || container.seccompConfined.isSome || pod.seccompConfined.isSome)
    s!"{subject} must set seccompProfile to RuntimeDefault or Localhost, itself or through the pod"
  ++ check .restricted (pod.windows || container.dropped.contains "ALL") s!"{subject} must drop ALL capabilities"
  ++ check .restricted (pod.windows || container.added.all (· == "NET_BIND_SERVICE"))
    s!"{subject} may only add the NET_BIND_SERVICE capability"

def PodSecurity.Pod.violations (pod : PodSecurity.Pod) : PodSecurity.Violations :=
  pod.hostNamespaces.flatMap (fun field => check .baseline false s!"the pod must not set {field}: true")
  ++ pod.volumes.flatMap (fun
    | (_, .allowed) => []
    | (name, .hostPath) => check .baseline false s!"volume {name} must not be a hostPath"
    | (name, .other) => check .restricted false s!"volume {name} uses a type restricted doesn't allow")
  ++ pod.sysctls.flatMap (fun name => check .baseline (baselineSysctls.contains name) s!"the pod must not set the sysctl {name}")
  ++ check .baseline pod.appArmorAnnotations "the pod must not turn AppArmor off with an annotation"
  ++ pod.toContext.violations "the pod" (pod.hostUsers == some false)
  ++ pod.containers.flatMap (·.violations pod)

class PodSecurityChecks {N : Type} (α : N → Type) where
  violations {ns : N} : α ns → PodSecurity.Violations

instance (priority := low) {α : N → Type} : PodSecurityChecks α := ⟨fun _ => []⟩

end Togepi
