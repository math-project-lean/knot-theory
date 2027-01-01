import P026GG28CapAssociatedReadback
import P026GG28CyclicAssociatedFibre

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
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre Geometry.GG02.Repair809
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingMetricDeck001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingBallCover001
open SourceActualCapCyclicCover

theorem incomingAction_fibre (hn : 0 < n) (p q : incomingCapBall)
    (h : incomingNativeBallMap n q = incomingNativeBallMap n p) :
    ∃ k, (incomingAction n hn).act k p = q := by
  obtain ⟨k,hk⟩ := (actual958_orbits n hn p q).mp h
  exact ⟨k, Subtype.ext hk⟩

theorem outgoingAction_fibre (hn : 0 < n) (p q : CapFilledCarrier x d n)
    (h : capBranchedProjection x d n q = capBranchedProjection x d n p) :
    ∃ k, (outgoingAction x d n hn).act k p = q := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k,hk⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn q p).mp h
  refine ⟨(k.val : ZMod n), ?_⟩
  rw [outgoingAction_natCast]
  exact hk.symm

variable {x d n S} {hn : 0 < n}
variable [NeZero n] (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)

/-- The regular incoming physical associated fibre is exactly the original
single GG26 fibre, with explicit quotient readback and inverse. -/
def incomingRegularFibreEquiv (p : incomingCapBall)
    (hp : incomingNormalCoordinate p.val ≠ 0) :
    V S hS hAb anchor ≃ Fibre (incomingAction n hn)
      (originalRho hS hAb hPositive anchor D20)
      (incomingNativeBallMap n) (incomingAction_projection n hn) (incomingNativeBallMap n p) :=
  fibreEquiv _ _ _ _ p (incomingAction_free n hn p hp) (incomingAction_fibre n hn p)

/-- The regular outgoing physical associated fibre is exactly that same
original GG26 fibre; no new fibre or auxiliary framing is supplied. -/
def outgoingRegularFibreEquiv (e : CapCyclicComplementCover x d n) :
    V S hS hAb anchor ≃ Fibre (outgoingAction x d n hn)
      (originalRho hS hAb hPositive anchor D20)
      (capBranchedProjection x d n) (outgoingAction_projection x d n hn)
      (capBranchedProjection x d n (capCoverInclusion x d n e)) :=
  fibreEquiv _ _ _ _ (capCoverInclusion x d n e) (outgoingAction_free x d n hn e)
    (outgoingAction_fibre x d n hn (capCoverInclusion x d n e))

theorem incomingRegularFibreEquiv_readback (p : incomingCapBall)
    (hp : incomingNormalCoordinate p.val ≠ 0) (v : V S hS hAb anchor) :
    (incomingRegularFibreEquiv (hn := hn) hS hAb hPositive anchor D20 p hp v).val =
      represented (incomingAction n hn) (originalRho hS hAb hPositive anchor D20) p v := rfl

theorem outgoingRegularFibreEquiv_readback (e : CapCyclicComplementCover x d n)
    (v : V S hS hAb anchor) :
    (outgoingRegularFibreEquiv (hn := hn) hS hAb hPositive anchor D20 e v).val =
      represented (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)
        (capCoverInclusion x d n e) v := rfl

theorem incomingRegularFibreEquiv_norm (p : incomingCapBall)
    (hp : incomingNormalCoordinate p.val ≠ 0) (v : V S hS hAb anchor) :
    fibreNorm (incomingAction n hn) (originalRho hS hAb hPositive anchor D20)
      (incomingRegularFibreEquiv (hn := hn) hS hAb hPositive anchor D20 p hp v).val = ‖v‖ := rfl

theorem outgoingRegularFibreEquiv_norm (e : CapCyclicComplementCover x d n)
    (v : V S hS hAb anchor) :
    fibreNorm (outgoingAction x d n hn) (originalRho hS hAb hPositive anchor D20)
      (outgoingRegularFibreEquiv (hn := hn) hS hAb hPositive anchor D20 e v).val = ‖v‖ := rfl

#print axioms incomingRegularFibreEquiv
#print axioms outgoingRegularFibreEquiv
end P026GG28CapAssociated
end KnotHolonomy.ContractRevision20261117.SourceForward0306
