import Togepi
import Togepi.Deployed
open Lean Togepi

namespace Tests.Platform

def machines (disk : String) (served : Option String := none) : Platform :=
  { name := "metal", desired := Json.mkObj [("disk", .str disk)]
    diff := fun _ => pure [s!"set disk {disk}"]
    apply := fun _ => pure s!"installed on {disk}\n"
    kubeconfig := fun access cluster => pure (served.map (s!"{·} {cluster} {access.settings.compress}")) }

def onMetal (disk : String) : Manifest := .of ado
  platform (machines disk) ado
    cluster "home" (namespaced "web" (pure ()))

#guard (onMetal "sda").clusters == [{ name := "home", connection := .platform "metal" }]
#guard (onMetal "sda").platforms.map (·.name) == ["metal"]
#guard (onMetal "sda").toYaml.startsWith "# platform metal\ndisk: sda\n---\n# home\n"

/--
error: could not synthesize default value for parameter 'distinctPlatforms' using tactics
---
error: platforms are declared more than once: metal
-/
#guard_msgs in
example : Manifest := .of ado
  platform (machines "sda") (cluster "home" (namespaced "web" (pure ())))
  platform (machines "sdb") (cluster "away" (namespaced "web" (pure ())))

def planned (deployed desired : Manifest) : List String :=
  let recorded := (Migration.stateOf deployed.exported).toOption.getD []
  let comparison := Migration.compareRecorded desired.acknowledged recorded (Migration.stateOfManifest desired) [none, some "home"]
  comparison.steps.map fun change => s!"{change.describe} {change.detail}"

#guard planned (onMetal "sda") (onMetal "sda") == []
#guard planned (onMetal "sda") (onMetal "nvme0n1") == ["update platform metal [disk]"]
#guard planned (.of (cluster "home" (namespaced "web" (pure ())))) (onMetal "sda") == ["create platform metal []"]

/-- info: (some (some "kubeconfig home {\"talosconfig\":\"/secrets/talosconfig\"}"), "platform metal to serve home") -/
#guard_msgs in
#eval show IO _ from do
  let manifest : Manifest := .of (platform (machines "sda" (some "kubeconfig")) (cluster "home" (namespaced "web" (pure ()))))
  let connections := manifest.connect
    { settings := [("metal", Json.mkObj [("talosconfig", .str "/secrets/talosconfig")])] }
  let reached ← connections.reach (some "home")
  return (reached.map (·.contents), connections.waitingFor "home")

end Tests.Platform
