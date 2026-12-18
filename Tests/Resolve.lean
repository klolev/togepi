import Togepi.Resolve
open Lean Togepi

namespace Tests.Resolve

def index : Json := ((Yaml.parse r#"apiVersion: v1
entries:
  cilium:
  - version: 1.20.5
    appVersion: 1.20.5
    urls: [cilium-1.20.5.tgz]
    digest: abc
  - version: 1.20.0-rc.1
    urls: [https://mirror.example.com/cilium-1.20.0-rc.1.tgz]
  - version: "1.9"
    appVersion: 1.10
    urls: []
"# (plainAsText := true)).toOption.getD []).headD .null

def versions := (chartVersions "https://helm.cilium.io" "cilium" index).toOption.getD []

#guard versions.map (fun v => (v.version, v.appVersion, v.url, v.digest)) ==
  [("1.20.5", "1.20.5", "https://helm.cilium.io/cilium-1.20.5.tgz", some "abc"),
   ("1.20.0-rc.1", "1.20.0-rc.1", "https://mirror.example.com/cilium-1.20.0-rc.1.tgz", none)]

#guard (chartVersions "https://helm.cilium.io/" "hubble" index).toOption.isNone
#guard absoluteUrl "https://charts.example.com/stable/" "x-1.0.0.tgz" == "https://charts.example.com/stable/x-1.0.0.tgz"

/-- error: cilium: no version matches ~3 -/
#guard_msgs in
#eval do
  let some requirement := Requirement.parse? "~3" | return ""
  choose "cilium" "~3" requirement (versions.map ChartVersion.version)

#guard lockfileYaml [("cilium", { requested := "~1.20", resolved := ⟨"1.20.5", "1.20.5"⟩, artifacts := [⟨"https://helm.cilium.io/cilium-1.20.5.tgz", "abc"⟩] })] ==
  "dependencies:\n  cilium:\n    appVersion: \"1.20.5\"\n    artifacts:\n      - sha256: abc\n        url: https://helm.cilium.io/cilium-1.20.5.tgz\n    requested: ~1.20\n    version: \"1.20.5\"\n"

#guard lockfileYaml [("ceph", { requested := "~20.2", resolved := ⟨"v20.2.5", "v20.2.5"⟩, artifacts := [], image := some ⟨"quay.io/ceph/ceph", "v20.2.5", "sha256:abc"⟩ })] ==
  "dependencies:\n  ceph:\n    appVersion: v20.2.5\n    image:\n      digest: sha256:abc\n      repository: quay.io/ceph/ceph\n      tag: v20.2.5\n    requested: ~20.2\n    version: v20.2.5\n"

def advertisement : String :=
  "001e# service=git-upload-pack\n0000015a2e58a3e6d9b466ce4d38c9f01745acfa71c3d291 HEAD\x00multi_ack symref=HEAD:refs/heads/main\n" ++
  "003f1111111111111111111111111111111111111111 refs/heads/main-old\n" ++
  "003d2e58a3e6d9b466ce4d38c9f01745acfa71c3d291 refs/heads/main\n0000"

#guard branchCommit advertisement "main" == some "2e58a3e6d9b466ce4d38c9f01745acfa71c3d291"
#guard branchCommit advertisement "main-old" == some "1111111111111111111111111111111111111111"
#guard branchCommit advertisement "dev" == none

example : Dependencies := { entries := { "app" := { version := "main", source := .git "https://example.com/app.git" } } }

end Tests.Resolve
