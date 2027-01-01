import SourceColourUnderDensity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02
open Geometry.GG26CanonicalFibre
open GG28Construction
open P037SameWitness
open NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

attribute [local instance] rColourTopo rColourMeas rColourBorel rColourT2
local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native

private theorem inverse_of_colour {Y : Type*}
    (P : Y → Fibre) (I : Fibre → Y) (T : Y → Y) (L : Fibre → Fibre) (v : Fibre)
    (h : P (T (I v)) = L (P (I v))) (hi : P (I v) = v) (hb : I (P (T (I v))) = T (I v)) :
    I (L v) = T (I v) :=
  (congrArg I (h.trans (congrArg L hi)).symm).trans hb

def original_inverse_colour (i : w.Q.D7.native.Chart) (z : Plane)
    (hz : z ∈ w.Q.D7.native.domain i) (L : (F) i →L[ℝ] (F) i) (v : Fibre) :=
  inverse_of_colour (fun q => (PS) i z q) (fun y => (SI) i z y)
    (tensorColour L) (fun y => spread (recolour ((clr) i) L) y) v
    (original_source_colour x d n S hS hAb pos anchor hn w hR i z hz L ((SI) i z v))
    (P038Geometry.originalPhysicalSource_source_inverse x d n S hS hAb pos anchor hn w.Q hR i z hz v)
    (P038Geometry.originalPhysicalSource_inverse_source
      x d n S hS hAb pos anchor hn w.Q hR i z hz (tensorColour L ((SI) i z v)))

#print axioms Knot036.Chart.original_inverse_colour

end Knot036.Chart
