import Togepi.Generate
import Tests.Regenerate
import Tests.Generated.Widget
import Tests.Generated.Widgets
import Tests.Generated.Machine
import Regex
open Lean Togepi

namespace Tests.Codegen

/-- info: generated modules are up to date -/
#guard_msgs in
#eval do
  for (path, source) in ← generated do
    unless (← IO.FS.readFile path) == source do
      IO.println s!"{path} is out of date: lake env lean --run Tests/Regenerate.lean"
      return
  IO.println "generated modules are up to date"

def widget : Object Generated.V1.Widget "prod" :=
  { metadata := { name := "gear" }
    body := { spec := {
      size := .Large
      port := 8080
      type := "spur"
      labels := { "color" := "red" }
      parts := { "tooth" := { count := 12 } }
      matrix := [[1, 2], [3]] } } }

#guard (toJson widget).compress ==
  "{\"apiVersion\":\"example.com/v1\",\"kind\":\"Widget\",\"metadata\":{\"name\":\"gear\",\"namespace\":\"prod\"},\"spec\":{\"labels\":{\"color\":\"red\"},\"matrix\":[[1,2],[3]],\"parts\":[{\"count\":12,\"name\":\"tooth\"}],\"port\":8080,\"size\":\"Large\",\"type\":\"spur\"}}"

def widgets : Manifest := { bundle := Generated.Widgets.bundle { VERSION := "1.2.0" } ++ ⟨[Namespace.object "prod", widget]⟩ }

#guard widgets.bundle.objects.map (toString ·.id) ==
  ["Namespace widgets", "Deployment widgets/widget-controller", "Namespace prod", "Widget prod/gear"]
#guard (Generated.Widgets.bundle { NAMESPACE := "gears", VERSION := "2.0.0" }).objects.map (·.json.compress) ==
  ["{\"apiVersion\":\"v1\",\"kind\":\"Namespace\",\"metadata\":{\"name\":\"gears\"}}",
   "{\"apiVersion\":\"apps/v1\",\"kind\":\"Deployment\",\"metadata\":{\"name\":\"widget-controller\",\"namespace\":\"gears\"},\"spec\":{\"replicas\":1,\"template\":{\"spec\":{\"containers\":[{\"image\":\"example.com/widget:2.0.0\",\"name\":\"controller\"}]}}}}"]

/--
error: could not synthesize default value for field 'valid' of 'Togepi.Manifest' using tactics
---
error: invalid bundle:
namespace widgets is declared more than once
duplicate object Deployment widgets/widget-controller
-/
#guard_msgs in
example : Manifest := { bundle := Generated.Widgets.bundle { VERSION := "1" } ++ Generated.Widgets.bundle { VERSION := "2" } }

/-- error: Fields missing: `VERSION` -/
#guard_msgs (substring := true) in
example := Generated.Widgets.bundle { NAMESPACE := "gears" }

#guard (placeholders "a ${X} ${Y:=1} ${Z:-two} ${W=3} ${bad thing} ${").map (fun p => (p.name, p.default)) ==
  [("X", none), ("Y", some "1"), ("Z", some "two"), ("W", some "3")]
#guard substituteVariables "${X}-${Y:=1}-${X}" [("X", "a"), ("Y", "b")] == "a-b-a"
#guard ["cilium-crds", "capi_controlplane.talos", "v2alpha1", "3scale"].map Codegen.pascal ==
  ["CiliumCrds", "CapiControlplaneTalos", "V2alpha1", "X3scale"]
#guard ["spec", "end", "x-kubernetes", "_ok", "9lives"].map Codegen.identifier == ["spec", "«end»", "«x-kubernetes»", "_ok", "«9lives»"]
#guard Codegen.literal "a\"b\\c\nd\x01" == "\"a\\\"b\\\\c\\nd\\x01\""

#guard ((Codegen.schemaModule "Extensions" "v1" .null
  [("Extension", Json.mkObj [("type", "string"), ("enum", toJson ["siderolabs/gvisor", "siderolabs/kata-containers"])])]).splitOn
  "inductive Extension where\n  | «siderolabs/gvisor»\n  | «siderolabs/kata-containers»\n").length == 2

end Tests.Codegen

namespace Tests.Codegen

#guard (widget : AnyObject).readyCheck? == some (.condition "Ready")

instance : Readiness Generated.V1.Widget := ⟨some (.condition "Available")⟩

#guard (widget : AnyObject).readyCheck? == some (.condition "Available")

#guard ((Codegen.schemaModule "Extensions" "v1" .null
  [("Extension", Json.mkObj [("type", "string"), ("enum", toJson ["siderolabs/gvisor", "siderolabs/kata-containers"])])]).splitOn
  "inductive Extension where\n  | «siderolabs/gvisor»\n  | «siderolabs/kata-containers»\n").length == 2

end Tests.Codegen

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let tokens := (Parser.getTokenTable (← getEnv)).values.filter fun token => Togepi.Codegen.identifier token == token
  unless tokens.isEmpty do throwError "tokens codegen would emit unescaped: {tokens}"

#guard Togepi.Codegen.identifier "public" == "«public»"

namespace Tests.Codegen

def gear (ns : Namespace) : Object Generated.V1.Widget ns :=
  { metadata.name := "gear"
    body.spec := {
      size := .Small, type := "spur", labels := { "color" := "red", "team" := "home" }
      address := some "fd00::1", timeout := some "1m", limits := { "cpu" := "500m", "parts" := 3 } } }

def gears : Manifest := .of (namespaced "prod" gear)

def broken (ns : Namespace) : Object Generated.V1.Widget ns :=
  { metadata.name := "broken"
    body.spec := {
      size := .Small
      replicas := some 5
      type := "worm"
      labels := { "reserved/owner" := "me", "app.example.com/tier" := "gold", "note" := String.ofList (List.replicate 64 'x'),
                  "team" := "a", "team-b" := "b", "-bad" := "c" }
      address := some "192.168.01.1"
      timeout := some "1m30s"
      parts := { "tooth" := { count := 0 }, "cog" := { count := 500 } }
      matrix := [[1], []]
      limits := { "cpu" := "500m", "memory" := "1GB" } } }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Widget prod/broken: spec: replicas and enabled must be set together
Widget prod/broken: spec: small widgets run at most 3 replicas
Widget prod/broken: spec: failed rule: !has(self.type) || self.type in ['spur', 'helical']
Widget prod/broken: spec: types start with s
Widget prod/broken: spec.address: address must be an IP address
Widget prod/broken: spec.labels: label keys under reserved/ belong to the operator
Widget prod/broken: spec.labels: label keys under example.com/ belong to the operator
Widget prod/broken: spec.labels: label keys must be qualified names
Widget prod/broken: spec.labels: labels total at most 120 bytes
Widget prod/broken: spec.labels: at most one team label
Widget prod/broken: spec.labels: label values are at most 63 characters
Widget prod/broken: spec.limits should be a quantity like 100m or 1Gi, not "1GB"
Widget prod/broken: spec.matrix: matrix rows can't be empty
Widget prod/broken: spec.parts.count: count must be positive
Widget prod/broken: spec.parts: a part comes at most 100 times
Widget prod/broken: spec.timeout: timeout is at most a minute
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" broken)

def deployed (ns : Namespace) : Object Generated.V1.Widget ns :=
  { metadata.name := "gear"
    body.spec := {
      size := .Small, type := "spur", replicas := some 3, enabled := some true
      labels := { "color" := "fixed-red", "team" := "home" }, parts := { "tooth" := { count := 12 } } } }

def changed (ns : Namespace) : Object Generated.V1.Widget ns :=
  { metadata.name := "gear"
    body.spec := {
      size := .Small, type := "helical", replicas := some 2, enabled := some true
      labels := { "color" := "fixed-blue", "team" := "away" }, parts := { "tooth" := { count := 5 }, "cog" := { count := 1 } } } }

def transitions (old new : Object Generated.V1.Widget "prod") : List String := (new : AnyObject).transitions (toJson old)

#guard transitions (deployed "prod") (deployed "prod") == []
#guard transitions (deployed "prod") (changed "prod") ==
  ["spec: type is immutable", "spec.labels: fixed label values can't change", "spec.parts: parts can't shrink",
   "spec.replicas: replicas can only grow"]
#guard (changed "prod" : AnyObject).transitions (Json.parse r#"{"spec": {"size": "Huge"}}"#).toOption.get! ==
  ["the deployed object doesn't fit this version's types: spec: size: expected one of Small, Large"]
#guard ((Decode.like (deployed "prod").body (toJson (deployed "prod"))).toOption.map toJson) == some (toJson (deployed "prod").body)

#guard ((Codegen.schemaModule "Extensions" "v1" .null
  [("Extension", Json.mkObj [("type", "string"), ("enum", toJson ["siderolabs/gvisor", "siderolabs/kata-containers"])])]).splitOn
  "inductive Extension where\n  | «siderolabs/gvisor»\n  | «siderolabs/kata-containers»\n").length == 2

end Tests.Codegen

namespace Tests.Codegen

def patterns : List String :=
  [ "^[A-Z]+(_[A-Z]+)+$", "^([^/]*[.])?rook[.]io/", "^(.+\\.)?(rbd|cephfs|nfs|nvmeof)?\\.csi\\.ceph\\.com$", "a|b+c"
  , "\\bword\\b", "^$", "x*", "[^a-c]{2,3}$", "\\d+\\s?\\w*", "(?i)hello", "colou?r", "^a.c" ]

def haystacks : List String :=
  [ "", "MON_DOWN", "mon_down", "A_", "app.rook.io/name", "rook.io/x", "x.rook.ioo/", "rbd.csi.ceph.com"
  , "a.cephfs.csi.ceph.com", "csi.ceph.com", "abbbc", "bc", "a word here", "swordfish", "xyz", "dd", "12 ab"
  , "HeLLo there", "color", "colour", "abc", "a\nc", "héllo wörld" ]

/-- info: the derivative matcher agrees with lean-regex on 276 cases -/
#guard_msgs in
#eval do
  let cases := patterns.flatMap fun pattern => haystacks.map (pattern, ·)
  for (pattern, haystack) in cases do
    let expected := (Regex.parse! pattern).test haystack
    unless Togepi.Cel.matchesRegex (Regex.Syntax.Parser.parse! pattern) haystack == expected do
      IO.println s!"{pattern} on {repr haystack}: lean-regex says {expected}"
  IO.println s!"the derivative matcher agrees with lean-regex on {cases.length} cases"

#guard ((Codegen.schemaModule "Extensions" "v1" .null
  [("Extension", Json.mkObj [("type", "string"), ("enum", toJson ["siderolabs/gvisor", "siderolabs/kata-containers"])])]).splitOn
  "inductive Extension where\n  | «siderolabs/gvisor»\n  | «siderolabs/kata-containers»\n").length == 2

end Tests.Codegen

namespace Tests.Codegen

def longName (ns : Namespace) : Object Generated.V1.Widget ns :=
  { metadata.name := "a-very-long-widget", body.spec := { size := .Large } }

/--
error: could not synthesize default value for parameter 'valid' using tactics
---
error: invalid bundle:
Widget prod/a-very-long-widget: widget names are at most 12 characters
-/
#guard_msgs in
example : Manifest := .of (namespaced "prod" longName)

open Tests.Generated.Machine in
#guard (toJson ({ name := "EPHEMERAL", provisioning := some { maxSize := "40Gi" } } : VolumeConfig)).compress ==
  "{\"apiVersion\":\"v1alpha1\",\"kind\":\"VolumeConfig\",\"name\":\"EPHEMERAL\",\"provisioning\":{\"maxSize\":\"40Gi\"}}"

open Tests.Generated.Machine in
#guard (toJson ({ nodeLabels := { "zone" := "a" }, role := some .worker } : MachineConfig)).compress ==
  "{\"nodeLabels\":{\"zone\":\"a\"},\"role\":\"worker\",\"version\":\"v1alpha1\"}"

#guard ((Codegen.schemaModule "Extensions" "v1" .null
  [("Extension", Json.mkObj [("type", "string"), ("enum", toJson ["siderolabs/gvisor", "siderolabs/kata-containers"])])]).splitOn
  "inductive Extension where\n  | «siderolabs/gvisor»\n  | «siderolabs/kata-containers»\n").length == 2

end Tests.Codegen
