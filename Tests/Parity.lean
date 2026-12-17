import Tests.Bundle
import Tests.Codegen
import Tests.Deployment
import Tests.Pod
import Tests.PodSecurity
import Tests.Read
import Tests.Rendered
import Tests.Volumes
import Togepi.Deployed
open Lean Togepi

/-! Every rule has to hold for hand-written objects and for the same objects coming out of a chart. -/

namespace Tests.Parity

def crd : Json := ((Yaml.parse (include_str "Fixtures/widget-crd.yaml")).toOption.getD []).headD .null
def schemas : Schemas := .load (Schemas.definitionsSource [crd])
def customKinds : List CustomKind := [Generated.V1.customWidget]

def rendered (objects : List AnyObject) : List AnyObject :=
  let siblings := objects.map fun o => (o.id, o.json)
  objects.map fun o =>
    { Helm.checked schemas customKinds (o.id.ns.getD "") siblings o.id o.json with declaredIn := o.declaredIn, cluster := o.cluster }

structure Facts where
  podSecurity : PodSecurity.Violations
  enforces : Option PodSecurity.Level
  claims : List ObjectId
  persistent : List Bool
  origin : Option String
  prunes : Bool
  deriving BEq

def facts (objects : List AnyObject) : List Facts := objects.map fun o =>
  { podSecurity := o.podSecurity, enforces := o.enforces, claims := o.claims objects, origin := o.origin, prunes := o.prune.isSome
    persistent := (Migration.stateOfObjects [o]).map (·.persistent) }

def same (objects : List AnyObject) : Bool :=
  let charted := rendered objects
  facts objects == facts charted && Bundle.problems [] objects == Bundle.problems [] charted

def manifests : List Manifest :=
  [ Codegen.gears, Bundle.prod, Bundle.withNamespace, Bundle.built, Bundle.labelled, Deployment.staged, Deployment.dependent
  , Deployment.layered, Deployment.single, Deployment.plain, Pod.isolatedManifest, PodSecurity.compliant
  , PodSecurity.privilegedButAllowed, Volumes.storage ]

#guard manifests.all fun manifest => same manifest.bundle.objects
#guard manifests.all fun manifest => (rendered manifest.bundle.objects).all (·.problems.isEmpty)

def refused : List (Builder Unit) :=
  [ namespaced "prod" fun ns => ado
      Volumes.data ns
      Volumes.single ns
      Volumes.single ns (name := "second")
  , namespaced "prod" (podSecurity := { enforce := .restricted }) (Tests.app "web") ]

#guard refused.all fun builder => !(Bundle.problems [] builder.bundle.objects).isEmpty && same builder.bundle.objects

def broken : AnyObject := Codegen.broken "prod"
#guard broken.problems.all ((rendered [broken]).flatMap (·.problems)).contains

def grown (replicas : Nat) : AnyObject :=
  ({ metadata.name := "gear", body.spec := { size := .Large, type := "spur", replicas := some replicas, enabled := some true } } : Object Generated.V1.Widget "prod")
#guard (grown 2).transitions (grown 3).json == ["spec.replicas: replicas can only grow"]
#guard (rendered [grown 2]).flatMap (·.transitions (grown 3).json) == ["spec.replicas: replicas can only grow"]
#guard (rendered [grown 3]).flatMap (·.transitions (grown 2).json) == []

def claims (objects : List Json) : Migration.State := Migration.stateOfObjects (namespaced "apps" (Rendered.release objects)).bundle.objects
def claimed : Migration.State := claims [Rendered.claim "ReadWriteOnce"]
#guard (claimed.filter (·.persistent)).map (toString ·.id) == ["PersistentVolumeClaim apps/data"]
#guard match Migration.generate {} claimed (claims []) with
  | .error problems => problems == ["removing PersistentVolumeClaim apps/data deletes PersistentVolumeClaim apps/data"]
  | .ok _ => false

end Tests.Parity
