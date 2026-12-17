module

public import Togepi.Core
public import Togepi.K8s.Core.V1.Pod
public import Togepi.Schema
public import Togepi.Cluster

@[expose] public section

open Lean (Json)

namespace Togepi.Rendered

def inside (value : Json) (path : List String) : Json := path.foldl Json.getObjValD value
def list (value : Json) (path : List String) : List Json := ((inside value path).getArr?).toOption.map Array.toList |>.getD []
def text (value : Json) (path : List String) : String := ((inside value path).getStr?).toOption.getD ""
def names (items : List Json) : List String := (items.map (text · ["name"])).filter (· != "")
def repeated (names : List String) : List String := (names.filter fun name => names.count name > 1).eraseDups

structure Pod where
  labels : Json
  annotations : Json
  spec : Json

def pod? (object : Json) : Option Pod :=
  let template := match text object ["kind"] with
    | "Pod" => some object
    | "Deployment" | "StatefulSet" | "DaemonSet" | "ReplicaSet" | "ReplicationController" | "Job" => some (inside object ["spec", "template"])
    | "CronJob" => some (inside object ["spec", "jobTemplate", "spec", "template"])
    | _ => none
  template.map fun template => ⟨inside template ["metadata", "labels"], inside template ["metadata", "annotations"], inside template ["spec"]⟩

def Pod.containers (pod : Pod) : List Json :=
  ["initContainers", "containers", "ephemeralContainers"].flatMap (list pod.spec [·])

def flag (value : Json) (path : List String) : Option Bool := (inside value path).getBool?.toOption

def context (value : Json) : PodSecurity.Context :=
  let profile (field : String) := text value [field, "type"]
  { runAsNonRoot := flag value ["runAsNonRoot"], runAsUser := (inside value ["runAsUser"]).getNat?.toOption
    seccompConfined := if profile "seccompProfile" == "" then none else some (profile "seccompProfile" != "Unconfined")
    appArmorConfined := profile "appArmorProfile" != "Unconfined"
    seLinuxAllowed := ["", "container_t", "container_init_t", "container_kvm_t", "container_engine_t"].contains (profile "seLinuxOptions")
      && text value ["seLinuxOptions", "user"] == "" && text value ["seLinuxOptions", "role"] == ""
    hostProcess := flag value ["windowsOptions", "hostProcess"] == some true }

def containerSecurity (container : Json) : PodSecurity.Container :=
  let own := inside container ["securityContext"]
  let capabilities (field : String) := (list own ["capabilities", field]).filterMap (·.getStr?.toOption)
  let handlers := [["livenessProbe"], ["readinessProbe"], ["startupProbe"], ["lifecycle", "postStart"], ["lifecycle", "preStop"]]
  { context own with
    name := text container ["name"], privileged := flag own ["privileged"] == some true
    allowPrivilegeEscalation := flag own ["allowPrivilegeEscalation"], added := capabilities "add", dropped := capabilities "drop"
    hostPorts := (list container ["ports"]).any fun port => ![Json.null, 0].contains (inside port ["hostPort"])
    handlerHosts := handlers.any fun handler => ["httpGet", "tcpSocket"].any fun action => text container (handler ++ [action, "host"]) != ""
    defaultProcMount := ["", "Default"].contains (text own ["procMount"]) }

def volumeKind (volume : Json) : PodSecurity.VolumeKind :=
  let allowed := ["configMap", "csi", "downwardAPI", "emptyDir", "ephemeral", "image", "persistentVolumeClaim", "projected", "secret"]
  let sources := (volume.getObj?.toOption.map (·.keys)).getD [] |>.filter (· != "name")
  if sources.contains "hostPath" then .hostPath else if sources.all allowed.contains then .allowed else .other

def Pod.security (pod : Pod) : PodSecurity.Pod :=
  let annotations := (pod.annotations.getObj?.toOption.map (·.toList)).getD []
  { context (inside pod.spec ["securityContext"]) with
    containers := pod.containers.map containerSecurity
    volumes := (list pod.spec ["volumes"]).map fun volume => (text volume ["name"], volumeKind volume)
    hostUsers := flag pod.spec ["hostUsers"]
    hostNamespaces := ["hostNetwork", "hostPID", "hostIPC"].filter (flag pod.spec [·] == some true)
    sysctls := names (list pod.spec ["securityContext", "sysctls"])
    appArmorAnnotations := annotations.all fun (key, value) =>
      let value := value.getStr?.toOption.getD ""
      !key.startsWith "container.apparmor.security.beta.kubernetes.io/"
        || value == "" || value == "runtime/default" || value.startsWith "localhost/"
    windows := text pod.spec ["os", "name"] == "windows" }

def podProblems (object : Json) (pod : Pod) : List String :=
  let volumes := names (list pod.spec ["volumes"])
    ++ (list object ["spec", "volumeClaimTemplates"]).map (text · ["metadata", "name"])
  (repeated (names pod.containers)).map (s!"more than one container is named {·}")
  ++ pod.containers.flatMap fun container =>
    let name := text container ["name"]
    let mounts := names (list container ["volumeMounts"] ++ list container ["volumeDevices"])
    (mounts.eraseDups.filter (!volumes.contains ·)).map (s!"container {name} mounts volume {·}, which the pod doesn't have")
    ++ (repeated (names (list container ["ports"]))).map (s!"container {name} has more than one port named {·}")

def serviceProblems (object : Json) : List String :=
  let ports := list object ["spec", "ports"]
  (repeated (names ports)).map (s!"more than one port is named {·}")
  ++ if ports.length > 1 && (names ports).length < ports.length then ["every port needs a name when there are several"] else []

def problems (object : Json) : List String :=
  if text object ["kind"] == "Service" then serviceProblems object
  else ((pod? object).map (podProblems object)).getD []

def namespaceLevel? (object : Json) : Option PodSecurity.Level :=
  if text object ["kind"] != "Namespace" then none else
  match text object ["metadata", "labels", "pod-security.kubernetes.io/enforce"] with
  | "privileged" => some .privileged
  | "baseline" => some .baseline
  | "restricted" => some .restricted
  | _ => none

def exclusiveClaim (object : Json) : Bool :=
  let modes := list object ["spec", "accessModes"]
  text object ["kind"] == "PersistentVolumeClaim" && !modes.isEmpty && modes.all [Json.str "ReadWriteOnce", "ReadWriteOncePod"].contains

/-- A claim is listed twice when several pods of the workload mount it. -/
def mountedClaims (ns : Namespace) (object : Json) : List ObjectId :=
  let kind := text object ["kind"]
  let colocated := inside object ["spec", "template", "spec", "affinity", "podAffinity", "requiredDuringSchedulingIgnoredDuringExecution"]
  if !["Pod", "Deployment", "StatefulSet", "DaemonSet", "ReplicaSet"].contains kind || colocated != .null then [] else
  let claims := (((pod? object).map fun pod => list pod.spec ["volumes"]).getD []).map (text · ["persistentVolumeClaim", "claimName"])
  let replicas := ((inside object ["spec", "replicas"]).getNat?).toOption.getD 1
  if replicas == 0 then [] else
  PersistentVolumeClaim.ids ns <| ((claims.filter (· != "")).eraseDups).flatMap
    (List.replicate (if kind == "DaemonSet" || replicas > 1 then 2 else 1))

def selects (selector labels : Json) : Bool :=
  match selector with
  | .obj fields => !fields.isEmpty && fields.toList.all fun (key, value) => inside labels [key] == value
  | _ => false

def unexposedPorts (objects : List (ObjectId × Json)) : ObjectId × Json → List String
  | (id, object) =>
    if text object ["kind"] != "Service" then [] else
    let selected := objects.filterMap fun (other, json) => do
      let pod ← pod? json
      if other.ns == id.ns && selects (inside object ["spec", "selector"]) pod.labels then some (other, pod) else none
    if selected.isEmpty then [] else
    let protocol (port : Json) := if text port ["protocol"] == "" then "TCP" else text port ["protocol"]
    let exposed := selected.flatMap fun (_, pod) => pod.containers.flatMap fun container =>
      (list container ["ports"]).map fun port => (text port ["name"], protocol port)
    (list object ["spec", "ports"]).filterMap fun port =>
      let target := text port ["targetPort"]
      if target == "" || exposed.contains (target, protocol port) then none
      else some s!"targets port {target}, which no container of {", ".intercalate (selected.map (toString ·.1))} exposes"

partial def generated : Json → Bool
  | .str text => text.contains generatedValue
  | .arr items => items.any generated
  | .obj fields => fields.any fun _ value => generated value
  | _ => false

def object (schemas : Schemas) (customKinds : List CustomKind) (ns : Namespace) (siblings : List (ObjectId × Json))
    (id : ObjectId) (json : Json) : AnyObject :=
  let plain : AnyObject :=
    { id, json, rendered := true
      podSecurity := ((pod? json).map (·.security.violations)).getD [], enforces := namespaceLevel? json
      exclusive := exclusiveClaim json, mounts := mountedClaims (id.ns.getD ns) json
      problems := if id.isCustomResourceDefinition then [] else
        (((schemas.check json).getD []) ++ problems json ++ unexposedPorts siblings (id, json)).map (s!"{id}: {·}") }
  match customKinds.find? (·.gvk == id.gvk) with
  | some kind => if generated json then plain else kind.attach plain
  | none => plain

def bundle (schemas : Schemas) (customKinds : List CustomKind) (documents : Bundle) : Bundle :=
  let siblings := documents.objects.map fun document => (document.id, document.json)
  ⟨siblings.map fun (id, json) =>
    if ObjectId.ofJson? json == some id then object schemas customKinds "default" siblings id json
    else { id, json, rendered := true, problems := [s!"{id}: isn't valid once its variables are filled in"] }⟩

end Togepi.Rendered
