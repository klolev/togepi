import Togepi
open Lean (Json ToJson toJson FromJson fromJson? JsonNumber)
open Togepi

namespace Tests.Generated.Gadget

structure ValuesCache where
  enabled : Option Json := none
  path : Option Json := none
  size : Option Json := none

instance : ToJson ValuesCache where
  toJson value := Json.mkObj ([
    optionalField "enabled" value.enabled,
    optionalField "path" value.path,
    optionalField "size" value.size].filterMap id)

structure ValuesExtra where
  hosts : Option Json := none

instance : ToJson ValuesExtra where
  toJson value := Json.mkObj ([
    optionalField "hosts" value.hosts].filterMap id)

structure ValuesGlobal where
  region : Option Json := none

instance : ToJson ValuesGlobal where
  toJson value := Json.mkObj ([
    optionalField "region" value.region].filterMap id)

structure ValuesImage where
  digest : Option Json := none
  repository : Option Json := none
  tag : Option Json := none

instance : ToJson ValuesImage where
  toJson value := Json.mkObj ([
    optionalField "digest" value.digest,
    optionalField "repository" value.repository,
    optionalField "tag" value.tag].filterMap id)

structure ValuesLeft where
  size : Option Json := none

instance : ToJson ValuesLeft where
  toJson value := Json.mkObj ([
    optionalField "size" value.size].filterMap id)

structure ValuesLogging where
  level : Option Json := none

instance : ToJson ValuesLogging where
  toJson value := Json.mkObj ([
    optionalField "level" value.level].filterMap id)

structure ValuesMetrics where
  enabled : Option Json := none
  port : Option Json := none

instance : ToJson ValuesMetrics where
  toJson value := Json.mkObj ([
    optionalField "enabled" value.enabled,
    optionalField "port" value.port].filterMap id)

inductive ValuesMode where
  | fast
  | safe

instance : ToJson ValuesMode where
  toJson
    | .fast => Json.str "fast"
    | .safe => Json.str "safe"

instance : FromJson ValuesMode where
  fromJson?
    | .str "fast" => pure .fast
    | .str "safe" => pure .safe
    | _ => .error "expected one of fast, safe"

instance : ToString ValuesMode where
  toString
    | .fast => "fast"
    | .safe => "safe"

structure ValuesProbesReadiness where
  period : Option Json := none

instance : ToJson ValuesProbesReadiness where
  toJson value := Json.mkObj ([
    optionalField "period" value.period].filterMap id)

structure ValuesProbes where
  liveness : Option Json := none
  readiness : Option ValuesProbesReadiness := none

instance : ToJson ValuesProbes where
  toJson value := Json.mkObj ([
    optionalField "liveness" value.liveness,
    optionalField "readiness" value.readiness].filterMap id)

structure ValuesRight where
  size : Option Json := none

instance : ToJson ValuesRight where
  toJson value := Json.mkObj ([
    optionalField "size" value.size].filterMap id)

structure ValuesScript where
  greeting : Option Json := none

instance : ToJson ValuesScript where
  toJson value := Json.mkObj ([
    optionalField "greeting" value.greeting].filterMap id)

structure ValuesService where
  type : Option String := none

instance : ToJson ValuesService where
  toJson value := Json.mkObj ([
    optionalField "type" value.type].filterMap id)

structure Values where
  arguments : Option (List String) := none
  cache : Option ValuesCache := none
  config : Option Json := none
  extra : Option ValuesExtra := none
  global : Option ValuesGlobal := none
  image : Option ValuesImage := none
  left : Option ValuesLeft := none
  legacy : Option Json := none
  logging : Option ValuesLogging := none
  metrics : Option ValuesMetrics := none
  mode : Option ValuesMode := none
  port : Option IntOrString := none
  probes : Option ValuesProbes := none
  /-- How many gadgets run -/
  replicas : Option Int := none
  resources : Option Json := none
  right : Option ValuesRight := none
  script : Option ValuesScript := none
  service : Option ValuesService := none

instance : ToJson Values where
  toJson value := Json.mkObj ([
    optionalField "arguments" value.arguments,
    optionalField "cache" value.cache,
    optionalField "config" value.config,
    optionalField "extra" value.extra,
    optionalField "global" value.global,
    optionalField "image" value.image,
    optionalField "left" value.left,
    optionalField "legacy" value.legacy,
    optionalField "logging" value.logging,
    optionalField "metrics" value.metrics,
    optionalField "mode" value.mode,
    optionalField "port" value.port,
    optionalField "probes" value.probes,
    optionalField "replicas" value.replicas,
    optionalField "resources" value.resources,
    optionalField "right" value.right,
    optionalField "script" value.script,
    optionalField "service" value.service].filterMap id)

def values (values : Values) : Json := toJson values

end Tests.Generated.Gadget
