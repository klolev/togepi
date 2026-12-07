import Tests.Fixtures
open Lean Togepi Tests

namespace Tests.Object

#guard (toJson (config "web" "prod")).compress ==
  "{\"apiVersion\":\"v1\",\"data\":{\"LOG_LEVEL\":\"debug\",\"port\":\"8080\"},\"kind\":\"ConfigMap\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"web-config\",\"namespace\":\"prod\"}}"

def credentials : Object (Secret Credentials) "prod" :=
  { metadata := { name := "creds" }, body := { data := { password := "hunter2" } } }

#guard (toJson credentials).compress ==
  "{\"apiVersion\":\"v1\",\"kind\":\"Secret\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"creds\",\"namespace\":\"prod\"},\"stringData\":{\"password\":\"hunter2\"},\"type\":\"Opaque\"}"

def labelled : Object (ConfigMap StringMap) "prod" AppLabels :=
  { metadata := { name := "x", labels := { app := "togepi", tier := "web" } }, body := { data := {} } }

#guard (toJson labelled).compress ==
  "{\"apiVersion\":\"v1\",\"data\":{},\"kind\":\"ConfigMap\",\"metadata\":{\"annotations\":{},\"labels\":{\"app.kubernetes.io/name\":\"togepi\",\"tier\":\"web\"},\"name\":\"x\",\"namespace\":\"prod\"}}"

#guard ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (Base64.encode ·.toUTF8) ==
  ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"]
#guard Base64.encode ⟨#[0, 255, 254, 253]⟩ == "AP/+/Q=="

def binary : Object (Secret Credentials) "prod" :=
  { metadata := { name := "binary" }, body := { data := { password := "x" }, binaryData := { "blob" := ⟨#[0, 255]⟩ } } }

def binaryConfig : Object (ConfigMap StringMap) "prod" :=
  { metadata := { name := "binary" }, body := { data := {}, binaryData := { "blob" := "foo".toUTF8 } } }

#guard (toJson binary).compress ==
  "{\"apiVersion\":\"v1\",\"data\":{\"blob\":\"AP8=\"},\"kind\":\"Secret\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"binary\",\"namespace\":\"prod\"},\"stringData\":{\"password\":\"x\"},\"type\":\"Opaque\"}"
#guard (toJson binaryConfig).compress ==
  "{\"apiVersion\":\"v1\",\"binaryData\":{\"blob\":\"Zm9v\"},\"data\":{},\"kind\":\"ConfigMap\",\"metadata\":{\"annotations\":{},\"labels\":{},\"name\":\"binary\",\"namespace\":\"prod\"}}"

end Tests.Object
