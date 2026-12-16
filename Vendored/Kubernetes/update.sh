#!/bin/sh
# usage: kubectl get --raw /openapi/v2 | update.sh v1.37.4
# The cluster has to run that version: only a running API server publishes the allowed values of a field.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/served.json"
curl -sSfL "https://raw.githubusercontent.com/kubernetes/kubernetes/$1/api/openapi-spec/swagger.json" -o "$work/published.json"
jq -cS --arg version "$1" --slurpfile served "$work/served.json" '
  def schema: {type, format, "$ref", enum, "x-kubernetes-list-map-keys",
    "x-kubernetes-list-type": (."x-kubernetes-list-type" | if . == "atomic" then null else . end), items: (.items | if . then schema else . end),
    additionalProperties: (.additionalProperties | if type == "object" then schema else . end)} | with_entries(select(.value != null));
  $served[0] as $cluster |
  if $version | startswith("v\($cluster.info.version | ltrimstr("v"))") then . else error("the cluster runs \($cluster.info.version), not \($version)") end |
  {version: $version, definitions: (.definitions | with_entries(.key as $name | .value |=
    (schema + {kinds: (."x-kubernetes-group-version-kind" // []), properties: ((.properties // {}) | with_entries(.key as $field | .value |=
      (schema * ($cluster.definitions[$name].properties[$field] // {} | {enum, items: (.items.enum | if . then {enum: .} else null end)}
        | with_entries(select(.value != null))))))})))}' "$work/published.json" > "$work/schemas.json"
mv "$work/schemas.json" schemas.json
