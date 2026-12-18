module

public import Togepi.Core.Bundle
public import Togepi.Helm.Text

@[expose] public section

open Lean (Json toJson)

namespace Togepi

def configAnnotation : String := "togepi.dev/config"
def valuesAnnotation : String := "togepi.dev/values"

def restarts (id : ObjectId) : Bool :=
  id.gvk.group == "apps" && ["Deployment", "StatefulSet", "DaemonSet"].contains id.gvk.kind

def podTemplate (json : Json) : Json := (json.getObjValD "spec").getObjValD "template"

def elements (json : Json) : List Json := match json with
  | .arr items => items.toList
  | _ => []

/-- The ConfigMaps and Secrets a workload's pods read. -/
def references (o : AnyObject) : List ObjectId :=
  if !restarts o.id then [] else
  let pod := (podTemplate o.json).getObjValD "spec"
  let named (kind field : String) (source : Json) : List ObjectId :=
    ((source.getObjValAs? String field).toOption.map (⟨⟨"", "v1", kind⟩, ·, o.id.ns⟩)).toList
  let both (configMap secret field : String) (source : Json) :=
    named "ConfigMap" "name" (source.getObjValD configMap) ++ named "Secret" field (source.getObjValD secret)
  let containers := elements (pod.getObjValD "containers") ++ elements (pod.getObjValD "initContainers")
  let environment := containers.flatMap fun container =>
    (elements (container.getObjValD "env")).flatMap (both "configMapKeyRef" "secretKeyRef" "name" <| ·.getObjValD "valueFrom")
      ++ (elements (container.getObjValD "envFrom")).flatMap (both "configMapRef" "secretRef" "name")
  let volumes := (elements (pod.getObjValD "volumes")).flatMap fun volume =>
    both "configMap" "secret" "secretName" volume
      ++ (elements ((volume.getObjValD "projected").getObjValD "sources")).flatMap (both "configMap" "secret" "name")
  (environment ++ volumes).eraseDups

def annotateTemplate (annotation text : String) (o : AnyObject) : AnyObject :=
  let template := podTemplate o.json
  let metadata := template.getObjValD "metadata"
  let annotations := (metadata.getObjValD "annotations").mergeObj (Json.mkObj [(annotation, toJson text)])
  let template := template.setObjVal! "metadata" (metadata.setObjVal! "annotations" annotations)
  { o with json := o.json.setObjVal! "spec" ((o.json.getObjValD "spec").setObjVal! "template" template) }

def configContents (object : Json) : String :=
  (Json.arr (#["data", "stringData", "binaryData"].map object.getObjValD)).compress

def fingerprint (text : String) : String := (Helm.sha256 text).take 16 |>.toString

/-- Marks pods with the config the manifest gives them, so changing it restarts them. -/
def configured (objects : List AnyObject) : List AnyObject :=
  objects.map fun o =>
    if !o.restartOnChange then o else
    let used := (references o).filterMap fun id => objects.find? fun other => other.id == id && other.cluster == o.cluster && other.external.isNone
    if used.isEmpty then o else annotateTemplate configAnnotation (fingerprint (String.join (used.map (configContents ·.json)))) o

/-- Every object, with stand-ins for the values that aren't in the code. -/
def Manifest.expected (m : Manifest) : List AnyObject :=
  let sampled := (Deferred.samples (fun _ => false) sampleDepth m.deferred).1.map ({ · with transitions := fun _ => [] })
  Bundle.ordered (configured ((m.bundle.objects ++ sampled).filter (·.external.isNone)))

def Manifest.externals (m : Manifest) : List External :=
  let (objects, externals) := Deferred.samples (fun _ => false) sampleDepth m.deferred
  let declared := (m.bundle.objects ++ objects).filterMap fun o => o.external.map (·.within o.cluster)
  (declared ++ externals).foldl (init := []) fun seen external =>
    if seen.any (·.toLiveObject == external.toLiveObject) then
      seen.map fun other => if other.toLiveObject == external.toLiveObject then { other with optional := other.optional && external.optional } else other
    else seen ++ [external]

def Manifest.toYaml (m : Manifest) : String :=
  let decides := (Deferred.samples (fun _ => false) sampleDepth m.deferred).2.map (·.toLiveObject)
  let values := m.externals.map fun external =>
    s!"# {external.toLiveObject} is {if external.producers.isNone then "supplied" else "produced"} when applied{if decides.contains external.toLiveObject then ", so what it decides below is a stand-in" else ""}\n"
  let platforms := m.platforms.map fun platform => s!"# platform {platform.name}\n" ++ Json.toYamlDocuments [platform.desired]
  String.join values ++ "---\n".intercalate (platforms ++ (Bundle.clusters m.expected).map fun cluster =>
    (cluster.map (s!"# {·}\n")).getD "" ++ Json.toYamlDocuments ((m.expected.filter (·.cluster == cluster)).map (·.json)))

end Togepi
