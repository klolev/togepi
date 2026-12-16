import Togepi.Cluster
import Togepi.Helm
open Lean Togepi Togepi.Helm

namespace Tests.Answers

#guard dateText timeLayout 1797434096 == "2026-12-16 15:14:56 +0000 UTC"
#guard dateText "Mon Jan _2 3:04PM 06" 951782400 == "Tue Feb 29 12:00AM 00"
#guard dateText "2006-01-02T15:04:05Z07:00" (-1) == "1969-12-31T23:59:59Z"
#guard time? (time 1797434096) == some 1797434096
#guard duration? "-1h30m" == some (-5400000000000)
#guard duration? "1.5s" == some 1500000000
#guard duration? "3 days" == none

def helmHashes : List (String × String) := [
  ("", "$2a$10$XJRTK2V8ZI43GN7TLGRRRuLEaDNuZzt1/hgE9ke9vg71/eLyz3vTy"),
  ("漢字🔑", "$2a$10$2MEpwlK0PuerdcLeHTWOF.5Ba7yNwkNfxXZiwVvU32/xeub7JsO06"),
  ("字FYY!kv5Z)Jr3)J", "$2a$10$ZVuV/Tm8oWGr/X1BiYLpBepJ0lAXoTRDe3NvDXMIR8v8L8GXM3K0G"),
  ("xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx", "$2a$10$su6ts5rif9VzbTAjaXZ4MuQcHvb/nFDds1Y4tP68OrYi3URzF2Sqe"),
  ("xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx", "$2a$10$ubRjcUGWUwvF8Lqx/Gg4i.yRVKR/mqFT3MX.LlF5zoxI.obMWBPEa")]

def saltOf (hash : String) : ByteArray :=
  let alphabet := "./ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".toList
  let number := ((hash.drop 7).take 22).toString.toList.foldl (fun number c => number * 64 + alphabet.idxOf c) 0 / 16
  ⟨((List.range 16).map fun index => (number >>> (8 * (15 - index))).toUInt8).toArray⟩

#guard helmHashes.all fun (password, hash) => bcrypt password (saltOf hash) == hash
#guard bcrypt "U*U" (saltOf "$2a$05$CCCCCCCCCCCCCCCCCCCCC.") 5 == "$2a$05$CCCCCCCCCCCCCCCCCCCCC.E5YPO9kmyuRGyh0XouQYb4YMJKvyOeW"

def source : String := r#"{{ $old := lookup "v1" "Secret" .Release.Namespace "login" }}
kind: Secret
password: {{ if $old }}{{ $old.data.password }}{{ else }}{{ randNumeric 6 | quote }}{{ end }}
expires: {{ now | dateModify "48h" | date "2006-01-02" | quote }}"#

def package : Except String Package := return {
  name := "gizmo", metadata := json% { "Name": "gizmo" }, values := json% {}
  templates := [("templates/all.yaml", (← Template.parse source).nodes)] }

def answered (answers : Option (Array Json)) : String :=
  match (do render (← package) .null "x" "ns" {} answers : Except Stop (List Json)) with
  | .ok objects => "\n".intercalate (objects.map (·.compress))
  | .error stop => toString stop

#guard answered none == "{\"expires\":\"" ++ generatedValue ++ "\",\"kind\":\"Secret\",\"password\":\"" ++ generatedValue ++ "\"}"
#guard answered (some #[]) == "unanswered: Togepi.Question.lookup \"v1\" \"Secret\" \"ns\" \"login\""
#guard answered (some #[json% {}]) == "unanswered: Togepi.Question.random 22"
#guard answered (some #[json% {}, 123456789]) == "unanswered: Togepi.Question.time"
#guard answered (some #[json% {}, 123456789, 1797434096]) == "{\"expires\":\"2026-12-18\",\"kind\":\"Secret\",\"password\":\"987654\"}"
#guard answered (some #[json% { "data": { "password": "kept" } }, 1797434096]) ==
  "{\"expires\":\"2026-12-18\",\"kind\":\"Secret\",\"password\":\"kept\"}"

#eval show IO Unit from do
  let authority ← ({ commonName := "gizmo/ca", days := 2, isAuthority := true } : CertificateRequest).issue
  let (certificate, key) ← ({ commonName := "*.gizmo", days := 1, names := ["*.gizmo.svc"], addresses := ["10.0.0.1", "::1"], authority } :
    CertificateRequest).issue
  unless key.startsWith "-----BEGIN RSA PRIVATE KEY-----" do throw <| .userError "the key isn't in Helm's format"
  IO.FS.withTempDir fun directory => do
    IO.FS.writeFile (directory / "authority") authority.1
    IO.FS.writeFile (directory / "certificate") certificate
    for purpose in ["sslserver", "sslclient"] do
      discard <| openssl #["verify", "-purpose", purpose, "-CAfile", (directory / "authority").toString, (directory / "certificate").toString]

end Tests.Answers
