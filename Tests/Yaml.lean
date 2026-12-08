import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Yaml

#guard (json% ["nginx:1.25", "/etc/web", "app.kubernetes.io/name", "a-b c"]).toYaml ==
  "- nginx:1.25\n- /etc/web\n- app.kubernetes.io/name\n- a-b c\n"

#guard (json% ["yes", "No", "on", "null", "~", "", "8080", "1.5", "0x1F", "1:20", ".inf", "-x", "a: b", "a #b", "x:", " pad", "#c", "*a"]).toYaml ==
  "- \"yes\"\n- \"No\"\n- \"on\"\n- \"null\"\n- \"~\"\n- \"\"\n- \"8080\"\n- \"1.5\"\n- \"0x1F\"\n- \"1:20\"\n- \".inf\"\n- \"-x\"\n- \"a: b\"\n- \"a #b\"\n- \"x:\"\n- \" pad\"\n- \"#c\"\n- \"*a\"\n"

#guard (json% [1, -2, 1.5, true, null]).toYaml == "- 1\n- -2\n- 1.5\n- true\n- null\n"

#guard (json% { "true": 1, "weird key": 2, "empty": {}, "none": [] }).toYaml ==
  "empty: {}\nnone: []\n\"true\": 1\nweird key: 2\n"

#guard (json% { "kept": "a\n", "stripped": "a\nb", "leading": " a\nb", "trailing": "a\n\n" }).toYaml ==
  "kept: |\n  a\nleading: \" a\\nb\"\nstripped: |-\n  a\n  b\ntrailing: \"a\\n\\n\"\n"

#guard (json% { "block": "one\n  two\n\nthree\n" }).toYaml == "block: |\n  one\n    two\n\n  three\n"

#guard (json% [{ "a": 1, "b": [{ "c": 2 }] }, [1, [2]], [], {}]).toYaml ==
  "- a: 1\n  b:\n    - c: 2\n- - 1\n  - - 2\n- []\n- {}\n"

#guard (json% "top\nlevel").toYaml == "|-\n  top\n  level\n"
#guard (json% 3).toYaml == "3\n"

/--
info: apiVersion: v1
data:
  LOG_LEVEL: debug
  port: "8080"
kind: ConfigMap
metadata:
  name: web-config
  namespace: default
---
apiVersion: rbac.authorization.k8s.io/v1
kind: ClusterRole
metadata:
  name: reader
rules:
  - apiGroups:
      - ""
    resources:
      - pods
    verbs:
      - get
-/
#guard_msgs in
#eval IO.print ({ bundle := ⟨[config "web" .default, role]⟩ } : Manifest).toYaml

end Tests.Yaml
