import Togepi
import Togepi.Resolve
import Togepi.Codegen
open Togepi

namespace Tests.Registry

#guard [("nginx" : String), "grafana/grafana", "docker.io/nginx", "quay.io/ceph/ceph", "localhost:5000/app"].map
    (fun repository => let registry := Registry.of repository; (registry.host, registry.name)) ==
  [ ("registry-1.docker.io", "library/nginx"), ("registry-1.docker.io", "grafana/grafana")
  , ("registry-1.docker.io", "library/nginx"), ("quay.io", "ceph/ceph"), ("localhost:5000", "app") ]

def proxied : Response := Response.parse
  "HTTP/1.1 200 Connection established\r\n\r\nHTTP/2 401\r\nwww-authenticate: Bearer realm=\"https://auth.example/token\",service=\"registry\",scope=\"repository:a/b:pull\"\r\nlink: </v2/a/b/tags/list?last=x&n=2>; rel=\"next\"\r\n\r\n{\"tags\":[]}"

#guard proxied.status == 401
#guard proxied.body == "{\"tags\":[]}"
#guard (proxied.headers.lookup "www-authenticate").map challengeParameters ==
  some [("realm", "https://auth.example/token"), ("service", "registry"), ("scope", "repository:a/b:pull")]
#guard nextPage proxied.headers == some "/v2/a/b/tags/list?last=x&n=2"

def ceph : Image := ⟨"quay.io/ceph/ceph", "v20.2.5", "sha256:abc"⟩

#guard (ceph : String) == "quay.io/ceph/ceph:v20.2.5@sha256:abc"
#guard (Codegen.pinModule "Vendor.Ceph" "v20.2.5" (some ceph)).splitOn "\n" |>.contains
  "def image : Image := ⟨\"quay.io/ceph/ceph\", \"v20.2.5\", \"sha256:abc\"⟩"

def pinned : Container "web" := { image := ceph }

#guard (Lean.toJson pinned).getObjValD "image" == "quay.io/ceph/ceph:v20.2.5@sha256:abc"

end Tests.Registry
