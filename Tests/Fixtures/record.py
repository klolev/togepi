"""Records what real helm makes of the gizmo chart into gizmo.json: python3 Tests/Fixtures/record.py"""
import json, pathlib, re, subprocess, tempfile

here = pathlib.Path(__file__).parent
cases = [
    {},
    {"extra": {"a": "1", "skip": "2", "z": "3"}, "nested": {"drop": None, "deep": {"y": 2}}, "global": {"region": "north"},
     "store": {"size": None, "global": {"zone": "b"}}, "tags": {"archive": True}, "archive": {"class": "cold"}, "replicas": 3},
    {"extra": {"a": "1", "stop": "2", "z": "3"}, "store": {"enabled": False}, "strings": []},
]

def helm(*arguments, text="", check=True):
    return subprocess.run(["helm", "template", *arguments], input=text, capture_output=True, text=True, check=check).stdout

def objects(values):
    output = helm("x", str(here / "gizmo"), "-n", "ns", "--include-crds", "--skip-tests", "--kube-version", "v1.37.4", "-f", "-",
                  text=json.dumps(values))
    with tempfile.TemporaryDirectory() as directory:
        chart = pathlib.Path(directory)
        (chart / "templates").mkdir()
        (chart / "Chart.yaml").write_text("apiVersion: v2\nname: c\nversion: 1.0.0\n")
        (chart / "templates" / "x.yaml").write_text(
            '{{ range $path, $_ := .Files.Glob "*.txt" }}\nJSON {{ $.Files.Get $path | fromYaml | toJson }}\n---\n{{ end }}')
        for index, text in enumerate(re.split(r"(?:^|\s*\n)---\s*", output)):
            if any(line.strip() and not line.startswith("#") for line in text.split("\n")):
                (chart / f"{index:03}.txt").write_text(text.rstrip() + "\n")
        return [json.loads(line[5:]) for line in helm(str(chart), "--debug", check=False).split("\n") if line.startswith("JSON ")]

recorded = [{"values": values, "objects": objects(values)} for values in cases]
(here / "gizmo.json").write_text(json.dumps(recorded, indent=1, ensure_ascii=False) + "\n")
