import P026GG28CyclicAssociatedQuotient
import P026GG28CapGlobalIncomingLaws
import P026GG28CapGlobalOutgoingLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)




set_option maxRecDepth 4096

set_option maxHeartbeats 200000
namespace P026GG28CapAssociated
open P026GG28CyclicAssociated
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingMetricDeck001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingBallCover001
open SourceActualCapCyclicCover

/-- The original incoming native cap ball, acted on by its exact finite cyclic deck. -/
def incomingAction (hn : 0 < n) : CyclicAction n incomingCapBall where
  act k p := ⟨actual958Ambient n k p.val, actual958_preserves_ball n k p⟩
  zero p := Subtype.ext (actual958_zero_apply n p.val)
  add k l p := Subtype.ext (actual958_add_apply n hn k l p.val)

/-- The original filled outgoing cyclic covering, including its original branch axis. -/
def outgoingAction (hn : 0 < n) : CyclicAction n (CapFilledCarrier x d n) where
  act k p := (capFilledPositiveDeck x d n)^[k.val] p
  zero p := by simp only [ZMod.val_zero, Function.iterate_zero_apply]
  add k l p := by
    letI : NeZero n := ⟨hn.ne'⟩
    rw [ZMod.val_add]
    have hp : Function.IsPeriodicPt (capFilledPositiveDeck x d n) n p :=
      capFilledPositiveDeck_iterate_period x d n p
    rw [hp.iterate_mod_apply]
    exact Function.iterate_add_apply _ _ _ _

theorem outgoingAction_natCast (hn : 0 < n) (m : ℕ) (p : CapFilledCarrier x d n) :
    (outgoingAction x d n hn).act (m : ZMod n) p = (capFilledPositiveDeck x d n)^[m] p := by
  change (capFilledPositiveDeck x d n)^[(m : ZMod n).val] p = _
  rw [ZMod.val_natCast]
  exact (show Function.IsPeriodicPt (capFilledPositiveDeck x d n) n p from
    capFilledPositiveDeck_iterate_period x d n p).iterate_mod_apply m

theorem incomingAction_projection (hn : 0 < n) (k : ZMod n) (p : incomingCapBall) :
    incomingNativeBallMap n ((incomingAction n hn).act k p) = incomingNativeBallMap n p := by
  exact (actual958_orbits n hn p ((incomingAction n hn).act k p)).mpr ⟨k,rfl⟩

theorem outgoingAction_projection (hn : 0 < n) (k : ZMod n) (p : CapFilledCarrier x d n) :
    capBranchedProjection x d n ((outgoingAction x d n hn).act k p) =
      capBranchedProjection x d n p := by
  change capBranchedProjection x d n ((capFilledPositiveDeck x d n)^[k.val] p) = _
  generalize k.val = m
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [Function.iterate_succ_apply', capFilledPositiveDeck_projection, hm]

theorem outgoingAction_free (hn : 0 < n) (e : CapCyclicComplementCover x d n)
    (k : ZMod n) (h : (outgoingAction x d n hn).act k (capCoverInclusion x d n e) =
      capCoverInclusion x d n e) : k = 0 := by
  letI : NeZero n := ⟨hn.ne'⟩
  have he := P026GG28CapFreeness.outgoing_positive_iterate_unique x d n e k.val 0 h
  simpa using he

theorem incomingAction_free (hn : 0 < n) (p : incomingCapBall)
    (hp : incomingNormalCoordinate p.val ≠ 0) (k : ZMod n)
    (h : (incomingAction n hn).act k p = p) : k = 0 := by
  apply P026GG28IncomingDeck.incoming_deck_regular_injective n hn p.val hp
  exact (congrArg Subtype.val h).trans (actual958_zero_apply n p.val).symm

variable {x d n S} {hn : 0 < n}
variable [NeZero n] (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)

abbrev originalRho := (GG26Data.ofActual x d S hS hAb hPositive anchor D20).action

abbrev IncomingTotal := Associated (incomingAction n hn) (originalRho hS hAb hPositive anchor D20)
abbrev OutgoingTotal := Associated (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)

/-- Exact original incoming physical base projection from the associated quotient. -/
def incomingPhysicalProjection : IncomingTotal (hn := hn) hS hAb hPositive anchor D20 → incomingCapBall :=
  projection (incomingAction n hn) (originalRho hS hAb hPositive anchor D20)
    (incomingNativeBallMap n) (incomingAction_projection n hn)

/-- Exact original outgoing physical base projection from the associated quotient. -/
def outgoingPhysicalProjection :=
  projection (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)
    (capBranchedProjection x d n) (outgoingAction_projection x d n hn)

/-- Literal regular incoming fibre vectors remain distinct after the same
original simultaneous cyclic quotient. -/
theorem incoming_regular_representation_injective (p : incomingCapBall)
    (hp : incomingNormalCoordinate p.val ≠ 0) :
    Injective (represented (incomingAction n hn) (originalRho hS hAb hPositive anchor D20) p) :=
  represented_injective _ _ _ (incomingAction_free n hn p hp)

/-- Literal regular outgoing fibre vectors remain distinct after quotienting
by the simultaneous original positive deck and original GG26 action. -/
theorem outgoing_regular_representation_injective (e : CapCyclicComplementCover x d n) :
    Injective (represented (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)
      (capCoverInclusion x d n e)) :=
  represented_injective _ _ _ (outgoingAction_free x d n hn e)

open P026GG28CapGlobalIncoming in
/-- Every genuine incoming arrow has the required physical associated-fibre
readback, using the exact original native cap lift on both sides. -/
theorem incoming_arrow_readback {a b : incomingCapBall}
    (A : P026GG28CapGlobalIncoming.FixedArrow x d n S hn a b)
    (z : E4) (hz : z ∈ A.base.source) (v : V S hS hAb anchor) :
    represented (incomingAction n hn) (originalRho hS hAb hPositive anchor D20)
      (incoming863InverseChart b (A.base z))
      (A.transition hS hAb hPositive anchor D20 z v) =
    represented (incomingAction n hn) (originalRho hS hAb hPositive anchor D20)
      (incoming863InverseChart a z) v := by
  have hs := A.source hz
  have ht := A.target (A.base.mapsTo hz)
  have hp : incoming863InverseChart b (A.base z) =
      (incomingAction n hn).act (A.index z) (incoming863InverseChart a z) := by
    apply Subtype.ext
    change (incoming863InverseChart b (A.base z)).val =
      actual958Ambient n (A.index z) (incoming863InverseChart a z).val
    rw [(incoming949_chart_exact b).2.2 _ ht, (incoming949_chart_exact a).2.2 _ hs]
    exact A.index_base_readback z hz
  rw [hp]
  exact represented_deck _ _ (A.index z) _ v

open P026GG28CapGlobalOutgoing in
/-- Every genuine outgoing arrow has the physical associated-fibre readback
on the original filled covering, including its actual regular cover patches. -/
theorem outgoing_arrow_readback {q r : actual962FullPiece x d n}
    (A : P026GG28CapGlobalOutgoing.FixedArrow x d n S hn q r)
    (z : E4) (hz : z ∈ A.base.source) (v : V S hS hAb anchor) :
    represented (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)
      (physicalLift x d n S hn r (A.base z))
      (A.transition hS hAb hPositive anchor D20 z v) =
    represented (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)
      (physicalLift x d n S hn q z) v := by
  rw [A.exponent_physical_readback z hz, ← outgoingAction_natCast x d n hn]
  exact represented_deck _ _ (A.exponent z : ZMod n) _ v

#print axioms incoming_arrow_readback
#print axioms outgoing_arrow_readback
#print axioms outgoing_regular_representation_injective
#print axioms incoming_regular_representation_injective
end P026GG28CapAssociated
end KnotHolonomy.ContractRevision20261117.SourceForward0306
