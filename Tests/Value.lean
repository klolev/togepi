import Togepi
import Togepi.Supply
import Tests.Codegen
open Lean Togepi

namespace Tests.Value

inductive Verbosity | debug | info deriving Field

structure Settings where
  replicas : Nat
  verbosity : Verbosity
  deriving Keys

structure Token where
  token : Sensitive String
  deriving Keys

structure WebLabels where
  app : String
  deriving Keys

def settings (ns : Namespace) : Value Settings ns := .input "web"
def written (replicas : Nat) (ns : Namespace) : Value Settings ns := .fixed "web" { replicas, verbosity := .info }
def token (ns : Namespace) : Value Token ns := .input "tunnel"

def web (data : Settings) (ns : Namespace) : Object (Deployment WebLabels []) ns :=
  { metadata.name := "web"
    body := { replicas := data.replicas, labels.app := "web"
              spec.containers := { "web" := { image := "web", env := { "TOKEN" := (token ns).key .token, "VERBOSITY" := (settings ns).key .verbosity } } } } }

def fromInputs : Manifest := .of ado
  namespaced "prod" ado
    token
    settings
    let data ← settings
    web data

def fromCode (replicas : Nat) : Fleet Unit := ado
  namespaced "prod" ado
    token
    written replicas
    let data ← written replicas
    web data

def three : Manifest := .of (fromCode 3)
def four : Manifest := .of (fromCode 4)
def dropped : Manifest := .of (namespaced "prod" (pure ()))
def emptied : Manifest := .of (pure () : Fleet Unit)

#guard fromInputs.inputs.map (toString ·.toLiveObject) == ["Secret prod/tunnel", "ConfigMap prod/web"]
#guard fromInputs.expected.map (toString ·.id) == ["Namespace prod", "Deployment prod/web"]
#guard three.expected.map (toString ·.id) == ["Namespace prod", "ConfigMap prod/web", "Deployment prod/web"]

def planned (deployed desired : Manifest) : List String :=
  let recorded := (Migration.stateOf deployed.exported).toOption.getD []
  let comparison := Migration.compareRecorded desired.acknowledged recorded (Migration.stateOfManifest desired) [none]
  comparison.steps.map (·.describe) ++ comparison.problems.map ("refused: " ++ ·) ++ comparison.notes

#guard planned three three == []
#guard planned fromInputs fromInputs == []
#guard planned three four == ["update ConfigMap prod/web", "update Deployment prod/web"]
#guard planned three fromInputs == ["update Deployment prod/web"]
#guard planned fromInputs three == ["update ConfigMap prod/web", "update Deployment prod/web"]
#guard planned fromInputs dropped == ["delete Deployment prod/web",
  "Secret prod/tunnel isn't an input any more, but it's kept: delete it yourself if nothing needs it",
  "ConfigMap prod/web isn't an input any more, but it's kept: delete it yourself if nothing needs it"]
#guard planned fromInputs emptied == ["refused: removing Namespace prod deletes Secret prod/tunnel, ConfigMap prod/web"]

def restartMark (manifest : Manifest) : Json :=
  ((manifest.expected.find? (·.id.gvk.kind == "Deployment")).map fun o =>
    ((podTemplate o.json).getObjValD "metadata").getObjValD "annotations").getD .null

#guard restartMark three != restartMark four
#guard restartMark fromInputs == .null

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle once its reads resolve:
Deployment prod/web uses Secret prod/tunnel, but nothing in the manifest declares it: add its value as a line
-/
#guard_msgs in
example : Manifest := .of ado
  namespaced "prod" ado
    settings
    let data ← settings
    web data

structure Provisioner where
  name : String
  deriving Keys

def provisioner (ns : Namespace) : Value Provisioner ns := .input "provisioner"
def fast (data : Provisioner) : Object StorageClass () := { metadata.name := "fast", body.provisioner := data.name }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
StorageClass fast uses the input ConfigMap prod/provisioner for provisioner, which can't change without replacing it: use a fixed value
-/
#guard_msgs in
example : Manifest := .of ado
  namespaced "prod" provisioner
  let data ← provisioner "prod"
  fast data

def leak (ns : Namespace) : Object (ConfigMap Token) ns := { metadata.name := "leak", body.data.token := "t" }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
ConfigMap prod/leak: it holds a sensitive field, so it has to be a Secret
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" leak)

def web? : Option External := fromInputs.inputs.find? (·.id.name == "web")
def faults (pairs : List (String × String)) : Option (List String × List String) :=
  web?.map fun input => input.faults (some (storing input.id pairs))

#guard faults [("replicas", "2"), ("verbosity", "debug")] == some ([], [])
#guard faults [("replicas", "two")] == some (["verbosity"], ["replicas should be a whole number"])

def parsed (text : String) : Except String (List (String × List (String × String))) :=
  (Supply.parse fromInputs.inputs text).map (·.map fun (input, pairs) => (Supply.label input, pairs))

#guard (parsed "prod/web:\n  replicas: 2\n  verbosity: info\nprod/tunnel:\n  token: 0123\n").toOption.map (·.mergeSort fun a b => a.1 ≤ b.1) ==
  some [("prod/tunnel", [("token", "0123")]), ("prod/web", [("replicas", "2"), ("verbosity", "info")])]
#guard (parsed "prod/web:\n  size: 2\n") matches .error "prod/web has no size"
#guard (parsed "prod/other:\n  size: 2\n") matches .error "prod/other isn't an input of this manifest: it has prod/tunnel, prod/web"
#guard ((Supply.select fromInputs.inputs "prod/web.replicas").map fun (input, key) => (Supply.label input, key)) matches .ok ("prod/web", some "replicas")
#guard Supply.template fromInputs.inputs == "prod/tunnel:\n  token: # text\nprod/web:\n  replicas: # a whole number\n  verbosity: # debug or info\n"

def quiet (ns : Namespace) := { web { replicas := 1, verbosity := .info } ns with metadata.restartOnChange := false }

#guard restartMark (.of ado
  namespaced "prod" ado
    token
    written 1
    quiet) == .null

structure Count where
  replicas : Nat
  deriving Keys

def count (ns : Namespace) : Value Count ns := .input "count"

def gear (data : Count) (ns : Namespace) : Object Tests.Generated.V1.Widget ns :=
  { metadata.name := "gear"
    body.spec := { size := .Small, replicas := some (data.replicas : Int), enabled := some true } }

def counted : Manifest := .of ado
  namespaced "prod" ado
    count
    let data ← count
    gear data

def unproven (replicas : String) : List String :=
  (Deferred.resolveAll (fun live => some (storing live.id [("replicas", replicas)])) 1 counted.deferred).flatMap (·.unproven)

#guard unproven "3" == []
#guard unproven "4" == ["Widget prod/gear: spec: small widgets run at most 3 replicas"]

end Tests.Value
