#!/bin/sh
# usage: update.sh v1.37.4
set -eu
cd "$(dirname "$0")"
curl -sSfL "https://raw.githubusercontent.com/kubernetes/kubernetes/$1/api/openapi-spec/swagger.json" | jq -cS --arg version "$1" '
  def schema: {type, format, "$ref", items: (.items | if . then schema else . end),
    additionalProperties: (.additionalProperties | if type == "object" then schema else . end)} | with_entries(select(.value != null));
  {version: $version, definitions: (.definitions | map_values(
    schema + {properties: ((.properties // {}) | map_values(schema)), kinds: (."x-kubernetes-group-version-kind" // [])}))}' > schemas.json
