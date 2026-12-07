import Togepi
import Togepi.Core.YamlParse
open Lean Togepi

namespace Tests.YamlParse

def parsed (input : String) : List String := ((Yaml.parse input).toOption.getD []).map (·.compress)

#guard parsed "a: 1\nb: [x, 'y', \"z\"]\nc: {d: null}\n" == [(json% {"a": 1, "b": ["x", "y", "z"], "c": {"d": null}}).compress]

#guard parsed "- yes\n- On\n- n\n- 'yes'\n- ~\n-\n- NULL\n- 0755\n- 0x1F\n- 1_000\n- -0b11\n- 1.5\n- .5\n- 1e3\n- 01.5\n- 1.20\n- 1:20\n- .inf\n- 1.2.3\n- 0.0.0.0\n" ==
  [(json% [true, true, false, "yes", null, null, null, 493, 31, 1000, -3, 1.5, 0.5, 1000, 1.5, 1.2, "1:20", ".inf", "1.2.3", "0.0.0.0"]).compress]

#guard parsed "- !!str 8080\n- !!int \"42\"\n- !!bool \"true\"\n" == [(json% ["8080", 42, true]).compress]

#guard parsed "base: &base {cpu: 1}\nuse: *base\n" == [(json% {"base": {"cpu": 1}, "use": {"cpu": 1}}).compress]

#guard parsed "# comment\nconfig: |\n  line one\n  line two\nfolded: >\n  a\n  b\n" ==
  [(json% {"config": "line one\nline two\n", "folded": "a b\n"}).compress]

#guard parsed "---\nkind: A\n---\n# only a comment\n---\nkind: B\n...\n" == [(json% {"kind": "A"}).compress, (json% {"kind": "B"}).compress]

#guard (Yaml.parse "a: [1, 2\n").toOption.isNone

def samples : List Json := [json% {
  "plain": "nginx:1.25", "path": "/etc/web",
  "ambiguous": ["yes", "No", "on", "Y", "n", "null", "~", "", "8080", "1.5", "0x1F", "0755", "1_000", "1:20", ".inf", "-x", "a: b", "a #b", "x:", " pad", "#c", "*a", "&a", "!t", "%p", "@a", "{x}", "[y]", "'q'", "\"d\"", "tab\there"],
  "numbers": [1, -2, 1.5, 0], "flags": [true, false], "nothing": null, "empty": {}, "none": [],
  "block": "line one\n  indented\n\nlast\n", "stripped": "a\nb", "kept": "a\n\n", "leading": " a\nb",
  "nested": [{"a": 1, "b": [{"c": 2}], "d": {}}, [1, [2]], [], {}],
  "weird key": 1, "true": 2, "": 3, "- k": 4, "k: v": 5, "0755": 6 }]

#guard samples.all fun j => parsed j.toYaml == [j.compress]
#guard parsed (Json.toYamlDocuments samples) == samples.map (·.compress)



#guard ((Yaml.parse "version: 1.20\nflag: yes\nn: 8080\nq: '1.20'\nnothing: ~\n" (plainAsText := true)).toOption.getD []).map (·.compress) ==
  [(json% {"version": "1.20", "flag": "yes", "n": "8080", "q": "1.20", "nothing": null}).compress]
end Tests.YamlParse
