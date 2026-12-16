import Togepi.Generate
import Togepi.Cluster
open Lean Togepi

namespace Tests.Random

def secret (password size : String) : Json := json% {
  "apiVersion": "v1", "kind": "Secret", "metadata": { "name": "login" },
  "data": { "password": $password, "size": $size } }

def config (second : String) : Json := json% {
  "apiVersion": "v1", "kind": "ConfigMap", "metadata": { "name": "settings" },
  "data": { "app.conf": $(s!"level: info\n{second}\nport: 80") } }

#guard (maskRandom "app" true [secret "a" "1", config "token: x"] [config "token: y", secret "b" "1"]).toOption ==
  some [secret generatedValue "1", config generatedValue]

#guard (maskRandom "app" false [secret "a" "1"] [secret "a" "1"]).toOption == some [secret "a" "1"]

#guard maskRandom "app" false [secret "a" "1"] [secret "b" "1"] matches .error
  "app: Secret login gets new random values on every render (data.password), so every togepi generate would replace them on the cluster; if the chart uses Helm's lookup to reuse them, set lookup := true on its release"

#guard restored (secret "live" "1") (secret generatedValue "2") == some (secret "live" "2")
#guard restored .null (secret generatedValue "2") == none
#guard restored .null (secret "a" "2") == some (secret "a" "2")

end Tests.Random
