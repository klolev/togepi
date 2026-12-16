import Togepi.Cluster
open Lean Togepi

namespace Tests.Random

def secret (password size : String) : Json := json% {
  "apiVersion": "v1", "kind": "Secret", "metadata": { "name": "login" },
  "data": { "password": $password, "size": $size } }

def config (token level : String) : Json := json% {
  "apiVersion": "v1", "kind": "ConfigMap", "metadata": { "name": "settings" },
  "data": { "app.conf": $(s!"level: {level}\ntoken: {token}\nport: 80") } }

#guard restored (secret "live" "1") (secret generatedValue "2") == some (secret "live" "2")
#guard restored .null (secret generatedValue "2") == none
#guard restored .null (secret "a" "2") == some (secret "a" "2")

#guard restored (config "live" "info") (config generatedValue "info") == some (config "live" "info")
#guard restored (config "live" "info") (config generatedValue "debug") == some (config "live" "debug")
#guard restored (config "two\nlines" "info") (config generatedValue "info") == some (config "two\nlines" "info")
#guard restored (config "two\nlines" "info") (config generatedValue "debug") == none

#guard (readableSecret (json% { "kind": "Secret", "data": { "password": "aGk=" } })).getObjValD "stringData" == json% { "password": "hi" }

end Tests.Random
