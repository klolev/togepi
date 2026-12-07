module

public import Togepi.K8s.Core.V1.Selector

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

structure PodTemplate (L : Type) [Keys L] (ports : List String) (ns : Namespace) where
  labels : L
  selector : Option (List (Keys.Key L)) := none
  spec : PodSpec ports ns

def PodTemplate.podSelector [Keys L] (t : PodTemplate L ports ns) : Selector ports ns :=
  .ofLabels t.labels t.selector t.spec.containerPorts

def PodTemplate.fields [Keys L] (t : PodTemplate L ports ns) : List (String × Json) :=
  [ ("selector", toJson t.podSelector)
  , ("template", Json.mkObj
      [ ("metadata", Json.mkObj [("labels", toJson (Keys.toStringMap t.labels))])
      , ("spec", toJson t.spec) ]) ]

class Workload (α : Namespace → Type) (ports : outParam (List String)) where
  podSelector {ns : Namespace} : α ns → Selector ports ns

def Object.selector [Workload α ports] (o : Object α ns l a) : Selector ports ns :=
  Workload.podSelector o.body

end Togepi
