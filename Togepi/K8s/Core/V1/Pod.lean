module

public import Togepi.K8s.Core.V1.ConfigMap
public import Togepi.K8s.Core.V1.Secret
public import Togepi.K8s.Core.V1.ServiceAccount
public import Togepi.K8s.Core.V1.PersistentVolumeClaim
public import Togepi.K8s.Core.V1.PortName
public import Togepi.K8s.Node.V1.RuntimeClass
meta import Togepi.K8s.Core.V1.PortName
public meta import Lean.Elab.Tactic

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

class KeySource (α : Namespace → Type) where
  keyRefField : String

instance : KeySource (ConfigMap K) := ⟨"configMapKeyRef"⟩
instance : KeySource (Secret K) := ⟨"secretKeyRef"⟩

structure EnvVar (ns : Namespace) where
  private mk ::
  source : Json
  uses : Option ObjectId := none

@[no_expose] def EnvVar.value (value : String) : EnvVar ns :=
  { source := Json.mkObj [("value", toJson value)] }

def EnvVar.reference (field name key : String) (optional : Bool) : Json :=
  Json.mkObj [("valueFrom", Json.mkObj [(field, compactObject
    [("name", toJson name), ("key", toJson key), ("optional", if optional then toJson true else .null)])])]

@[no_expose] def EnvVar.fromKey [HasKeys α] [KeySource α] (ref : KeyRef α ns) : EnvVar ns :=
  { source := EnvVar.reference (KeySource.keyRefField α) ref.name (Keys.name ref.key) (Keys.optional ref.key) }

@[no_expose] def EnvVar.fromValue [Keys K] (ref : ValueKey K ns) : EnvVar ns :=
  { source := EnvVar.reference (if Keys.sensitive K then "secretKeyRef" else "configMapKeyRef") ref.value.name (Keys.name ref.key)
      (Keys.optional ref.key)
    uses := some ref.value.id }

instance : Coe String (EnvVar ns) := ⟨EnvVar.value⟩
instance [HasKeys α] [KeySource α] : CoeOut (KeyRef α ns) (EnvVar ns) := ⟨EnvVar.fromKey⟩

instance [Keys K] : CoeOut (ValueKey K ns) (EnvVar ns) := ⟨EnvVar.fromValue⟩

instance : ToJson (EnvVar ns) := ⟨(·.source)⟩

inductive VolumeSource
  | configMap (name : String)
  | secret (name : String)
  | claim (name : String) (exclusive : Bool)
  | claimTemplate (name : String)
  | emptyDir (name : String)

def VolumeSource.volumeName : VolumeSource → String
  | .configMap name => s!"cm-{name}"
  | .secret name => s!"secret-{name}"
  | .claim name _ => s!"pvc-{name}"
  | .claimTemplate name => name
  | .emptyDir name => s!"tmp-{name}"

def VolumeSource.template? : VolumeSource → Option String
  | .claimTemplate name => some name
  | _ => none

def VolumeSource.exclusiveClaim? : VolumeSource → Option String
  | .claim name true => some name
  | _ => none

structure Volume (ns : Namespace) where
  source : VolumeSource
  readOnly : Bool := false
  subPath : Option String := none
  uses : Option ObjectId := none

def Volume.name (v : Volume ns) : String := v.source.volumeName

def Volume.configMap (ref : Reference (ConfigMap K) ns) : Volume ns := { source := .configMap ref.name }
def Volume.secret (ref : Reference (Secret K) ns) : Volume ns := { source := .secret ref.name }
def Volume.value [Keys K] (value : Value K ns) : Volume ns :=
  { source := if Keys.sensitive K then .secret value.name else .configMap value.name, uses := some value.id }
def Volume.claim (claim : Object PersistentVolumeClaim ns) : Volume ns :=
  { source := .claim claim.metadata.name claim.body.exclusive }
def Volume.claimTemplate (name : String) : Volume ns := { source := .claimTemplate name }
def Volume.emptyDir (name : String) : Volume ns := { source := .emptyDir name }

def Volume.asReadOnly (v : Volume ns) : Volume ns := { v with readOnly := true }
def Volume.at (v : Volume ns) (subPath : String) : Volume ns := { v with subPath := some subPath }

instance : ToJson (Volume ns) where
  toJson v :=
    let source := match v.source with
      | .configMap name => [("configMap", Json.mkObj [("name", toJson name)])]
      | .secret name => [("secret", Json.mkObj [("secretName", toJson name)])]
      | .claim name _ => [("persistentVolumeClaim", Json.mkObj [("claimName", toJson name)])]
      | .emptyDir _ => [("emptyDir", Json.mkObj [])]
      | .claimTemplate _ => []
    Json.mkObj (("name", toJson v.name) :: source)

def Volume.mountJson (v : Volume ns) (mountPath : String) : Json :=
  compactObject
    [ ("name", toJson v.name), ("mountPath", toJson mountPath)
    , ("readOnly", if v.readOnly then toJson true else .null), ("subPath", toJson v.subPath) ]

def optionalObject (fields : List (String × Json)) : Json :=
  if fields.all (·.2 matches .null | .arr #[]) then .null else compactObject fields

inductive SeccompProfile
  | runtimeDefault
  | unconfined
  | localhost (path : String)
  deriving DecidableEq, Repr

instance : ToJson SeccompProfile where
  toJson
    | .runtimeDefault => Json.mkObj [("type", "RuntimeDefault")]
    | .unconfined => Json.mkObj [("type", "Unconfined")]
    | .localhost path => Json.mkObj [("type", "Localhost"), ("localhostProfile", toJson path)]

abbrev AppArmorProfile := SeccompProfile

structure Capabilities where
  add : List String := []
  drop : List String := []

instance : ToJson Capabilities := ⟨fun c => optionalObject [("add", toJson c.add), ("drop", toJson c.drop)]⟩

structure SecurityContext where
  runAsNonRoot : Option Bool := none
  runAsUser : Option Nat := none
  runAsGroup : Option Nat := none
  privileged : Option Bool := none
  allowPrivilegeEscalation : Option Bool := none
  readOnlyRootFilesystem : Option Bool := none
  capabilities : Capabilities := {}
  seccompProfile : Option SeccompProfile := none
  appArmorProfile : Option AppArmorProfile := none

instance : ToJson SecurityContext where
  toJson c := optionalObject
    [ ("runAsNonRoot", toJson c.runAsNonRoot), ("runAsUser", toJson c.runAsUser), ("runAsGroup", toJson c.runAsGroup)
    , ("privileged", toJson c.privileged), ("allowPrivilegeEscalation", toJson c.allowPrivilegeEscalation)
    , ("readOnlyRootFilesystem", toJson c.readOnlyRootFilesystem), ("capabilities", toJson c.capabilities)
    , ("seccompProfile", toJson c.seccompProfile), ("appArmorProfile", toJson c.appArmorProfile) ]

structure PodSecurityContext where
  runAsNonRoot : Option Bool := none
  runAsUser : Option Nat := none
  runAsGroup : Option Nat := none
  fsGroup : Option Nat := none
  supplementalGroups : List Nat := []
  seccompProfile : Option SeccompProfile := none

instance : ToJson PodSecurityContext where
  toJson c := optionalObject
    [ ("runAsNonRoot", toJson c.runAsNonRoot), ("runAsUser", toJson c.runAsUser), ("runAsGroup", toJson c.runAsGroup)
    , ("fsGroup", toJson c.fsGroup), ("supplementalGroups", toJson c.supplementalGroups)
    , ("seccompProfile", toJson c.seccompProfile) ]

structure Amounts where
  cpu : Option String := none
  memory : Option String := none

instance : ToJson Amounts := ⟨fun a => optionalObject [("cpu", toJson a.cpu), ("memory", toJson a.memory)]⟩

def Amounts.problems (path : String) (a : Amounts) : List String :=
  [("cpu", a.cpu), ("memory", a.memory)].flatMap fun (name, amount) =>
    (amount.map (Quantity.problems s!"{path}.{name}")).getD []

structure Resources where
  requests : Amounts := {}
  limits : Amounts := {}

instance : ToJson Resources := ⟨fun r => optionalObject [("requests", toJson r.requests), ("limits", toJson r.limits)]⟩

structure Container (ns : Namespace) where
  image : String
  command : List String := []
  args : List String := []
  workingDir : Option String := none
  env : KeyMap (EnvVar ns) := {}
  ports : KeyMap Nat := {}
  volumeMounts : KeyMap (Volume ns) := {}
  securityContext : SecurityContext := {}
  resources : Resources := {}

instance : ToJson (Container ns) where
  toJson c := compactObject
    [ ("image", toJson c.image), ("command", toJson c.command), ("args", toJson c.args), ("workingDir", toJson c.workingDir)
    , ("env", c.env.toNamedList)
    , ("ports", toJson <| c.ports.entries.map fun (name, port) =>
        Json.mkObj [("name", toJson name), ("containerPort", toJson port)])
    , ("volumeMounts", toJson <| c.volumeMounts.entries.map fun (path, v) => v.mountJson path)
    , ("securityContext", toJson c.securityContext), ("resources", toJson c.resources) ]

def Container.portNames (containers : KeyMap (Container ns)) : List String :=
  containers.entries.flatMap (·.2.ports.keys)

structure DistinctPorts (ports : List (String × Nat)) : Prop where
  names : (ports.map (·.1)).eraseDups = ports.map (·.1)
  numbers : (ports.map (·.2)).eraseDups = ports.map (·.2)

open Lean Elab Tactic Meta in
elab "distinct_ports" : tactic => do
  let_expr DistinctPorts ports := ← instantiateMVars (← getMainTarget)
    | throwError "distinct_ports: unexpected goal"
  if let some (_, entries) := (← reduce ports).listLit? then
    let pairs := entries.filterMap fun (e : Expr) => match_expr e with
      | Prod.mk _ _ name number => match name, number with
        | .lit (.strVal name), .lit (.natVal number) => some (name, number)
        | _, _ => none
      | _ => none
    let names := pairs.map (·.1)
    let duplicated := (names.filter fun n => names.count n > 1).eraseDups
    unless duplicated.isEmpty do
      throwError "port names used more than once: {String.intercalate ", " duplicated}"
    let numbers := pairs.map (·.2)
    for number in (numbers.filter fun n => numbers.count n > 1).eraseDups do
      let users := pairs.filter (·.2 == number) |>.map (·.1)
      throwError "port {number} is used by more than one port: {String.intercalate ", " users}"
  evalTactic (← `(tactic| exact ⟨rfl, rfl⟩))

def Container.volumes (containers : KeyMap (Container ns)) : List (Volume ns) :=
  containers.entries.flatMap fun (_, c) => c.volumeMounts.entries.map (·.2)

def Container.portEntries (containers : KeyMap (Container ns)) : List (String × Nat) :=
  containers.entries.flatMap (·.2.ports.entries)

structure PortsMatch (declared exposed : List String) : Prop where
  valid : exposed.all validPortName = true
  undeclared : exposed.filter (!declared.contains ·) = []
  unexposed : declared.filter (!exposed.contains ·) = []

open Lean Elab Tactic Meta in
elab "ports_match" : tactic => do
  let_expr PortsMatch declared exposed := ← instantiateMVars (← getMainTarget)
    | throwError "ports_match: unexpected goal"
  let exposed ← reduce exposed
  if (← instantiateMVars declared).getAppFn.isMVar then
    unless ← isDefEq declared exposed do throwError "ports_match: could not infer the port list"
  if let (some declared, some exposed) := (stringLits? (← reduce (← instantiateMVars declared)), stringLits? exposed) then
    let invalid := exposed.filter (!validPortName ·)
    unless invalid.isEmpty do
      throwError "invalid port names (1-15 lowercase letters, digits or single '-', with at least one letter): {String.intercalate ", " invalid}"
    let undeclared := exposed.filter (!declared.contains ·)
    let unexposed := declared.filter (!exposed.contains ·)
    unless undeclared.isEmpty do
      throwError "containers expose ports missing from the declared port list: {String.intercalate ", " undeclared}"
    unless unexposed.isEmpty do
      throwError "declared ports that no container exposes: {String.intercalate ", " unexposed}"
  evalTactic (← `(tactic| exact ⟨rfl, rfl, rfl⟩))

def Container.uses (containers : KeyMap (Container ns)) : List ObjectId :=
  (containers.entries.flatMap fun (_, c) =>
    c.env.entries.filterMap (·.2.uses) ++ c.volumeMounts.entries.filterMap (·.2.uses)).eraseDups

structure PodSpec (ports : List String) (ns : Namespace) where
  containers : KeyMap (Container ns)
  serviceAccount : Option (Reference ServiceAccount ns) := none
  automountServiceAccountToken : Option Bool := none
  runtimeClass : Option (Reference RuntimeClass ()) := none
  hostUsers : Option Bool := none
  securityContext : PodSecurityContext := {}
  portsMatch : PortsMatch ports (Container.portNames containers) := by ports_match
  distinctPorts : DistinctPorts (Container.portEntries containers) := by distinct_ports

def SeccompProfile.confined : SeccompProfile → Bool
  | .unconfined => false
  | .runtimeDefault | .localhost _ => true

def PodSpec.security (s : PodSpec ports ns) : PodSecurity.Pod :=
  let pod := s.securityContext
  { runAsNonRoot := pod.runAsNonRoot, runAsUser := pod.runAsUser, seccompConfined := pod.seccompProfile.map (·.confined)
    hostUsers := s.hostUsers
    containers := s.containers.entries.map fun (name, c) =>
      let context := c.securityContext
      { name, runAsNonRoot := context.runAsNonRoot, runAsUser := context.runAsUser
        seccompConfined := context.seccompProfile.map (·.confined), appArmorConfined := context.appArmorProfile.all (·.confined)
        privileged := context.privileged == some true
        allowPrivilegeEscalation := context.allowPrivilegeEscalation
        added := context.capabilities.add, dropped := context.capabilities.drop } }

def PodSpec.problems (s : PodSpec ports ns) : List String :=
  s.containers.entries.flatMap fun (name, c) =>
    c.resources.requests.problems s!"container {name}: requests" ++ c.resources.limits.problems s!"container {name}: limits"

def PodSpec.containerPorts (s : PodSpec ports ns) : List (String × Nat) :=
  Container.portEntries s.containers

def PodSpec.volumes (s : PodSpec ports ns) : List (Volume ns) :=
  (Container.volumes s.containers).foldl (init := []) fun acc v =>
    if v.source.template?.isSome || acc.any (·.name == v.name) then acc else acc ++ [{ source := v.source }]

def PodSpec.claimTemplateNames (s : PodSpec ports ns) : List String :=
  (Container.volumes s.containers |>.filterMap (·.source.template?)).eraseDups

def PodSpec.exclusiveClaims (s : PodSpec ports ns) : List String :=
  (Container.volumes s.containers |>.filterMap (·.source.exclusiveClaim?)).eraseDups

instance : ToJson (PodSpec ports ns) where
  toJson s := compactObject
    [ ("containers", s.containers.toNamedList), ("volumes", toJson s.volumes)
    , ("serviceAccountName", toJson (s.serviceAccount.map (·.name)))
    , ("automountServiceAccountToken", toJson s.automountServiceAccountToken)
    , ("runtimeClassName", toJson (s.runtimeClass.map (·.name))), ("hostUsers", toJson s.hostUsers)
    , ("securityContext", toJson s.securityContext) ]

structure Pod (ports : List String) (ns : Namespace) where
  spec : PodSpec ports ns
  noClaimTemplates : spec.claimTemplateNames = [] := by
    names_absent "volume claim templates can only be used in a StatefulSet"

instance : ToJson (Pod ports ns) := ⟨fun p => Json.mkObj [("spec", toJson p.spec)]⟩

instance : Kind (Pod ports) := ⟨⟨"", "v1", "Pod"⟩⟩
instance : Readiness (Pod ports) := ⟨some (.condition "Ready")⟩
instance : PodSecurityChecks (Pod ports) := ⟨fun p => p.spec.security.violations⟩
instance : Validations (Pod ports) := ⟨fun _ p => p.spec.problems⟩
instance : ExclusiveClaims (Pod ports) where
  exclusiveClaims := fun {ns} p => PersistentVolumeClaim.ids ns p.spec.exclusiveClaims
  uses := (Container.uses ·.spec.containers)

end Togepi
