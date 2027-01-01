import FastBound
import P053DeckPhysicalAdjoint
import GeometryOriginalOutputPairing

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000

open Set
open scoped InnerProductSpace

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDCharacteristicNumbers

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

variable (Q : P026OriginalContext.C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local notation "A" => Q.D7.native
local notation "F" => GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "g" => Q.D8.metric
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
local notation "B" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D28.native
local notation "R" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn Q hR

theorem ordered_physical_pair (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (u v : NativeOrdered 4 1 (F i)) :
    (ρ) i z * P053.DeckPhysicalPairing.orderedPairingCLM (A) (F) (g) i z 1 u v =
      inner ℝ ((R) i z u) ((R) i z v) := by
  have hNative := P053.DeckPhysicalPairing.orderedPairingCLM_eq (A) (F) (g) i z 1 hz u v
  have hFrame := P038Geometry.actualSourceFrame_intrinsic_pairing (g) (B) i z hz u v
  have hPhysical := P038Geometry.originalPhysicalSource_pairing
    x d n S hS hAb pos anchor hn Q hR i z hz u v
  have hScaled := congrArg (fun a : ℝ => (ρ) i z * a) (hNative.trans hFrame.symm)
  exact hScaled.trans hPhysical.symm

#print axioms ordered_physical_pair

end Knot036.Chart
