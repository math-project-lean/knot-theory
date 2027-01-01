import P026GG28OutgoingLocality
import P026GG28CapLocality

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

namespace P026GG28CapFreeness
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceActualCapSlitDeck

/-- On the original regular cyclic cover, equality of positive iterates
forces equality of their genuine finite cyclic indices. -/
theorem outgoing_positive_iterate_unique
    (e : CapCyclicComplementCover x d n) (a b : ℕ)
    (same : (capFilledPositiveDeck x d n)^[a] (capCoverInclusion x d n e) =
      (capFilledPositiveDeck x d n)^[b] (capCoverInclusion x d n e)) :
    (a : ZMod n) = (b : ZMod n) := by
  rw [capFilledPositiveDeck_iterate_cover, capFilledPositiveDeck_iterate_cover] at same
  have eqCover : (capPositiveDeck x d n)^[a] e = (capPositiveDeck x d n)^[b] e :=
    Sum.inl.inj same
  let y := capCyclicCoverProjection x d n e
  let f : (capCyclicCoverProjection x d n) ⁻¹' {y} := ⟨e, rfl⟩
  have eqFibre : (SourceActualCapSlitDeck.capPositiveDeckFiber x d n y)^[a] f =
      (SourceActualCapSlitDeck.capPositiveDeckFiber x d n y)^[b] f := by
    apply Subtype.ext
    simpa only [capPositiveDeckFiber_iterate_val] using eqCover
  have eqCoord := congrArg (SourceActualCapSlitDeck.capCyclicFiberCoordinate x d n y) eqFibre
  rw [capPositiveDeckFiber_iterate_coordinate, capPositiveDeckFiber_iterate_coordinate] at eqCoord
  exact add_left_cancel eqCoord

/-- An actual incoming deck germ has a unique original finite index,
including at the axis because the first jet is faithful there. -/
theorem incoming_deck_germ_unique (hn : 0 < n) (a b : ZMod n) (z : E4)
    (same : Geometry.GG02.Incoming809.actual958AmbientCLE n a =ᶠ[𝓝 z] Geometry.GG02.Incoming809.actual958AmbientCLE n b) : a = b := by
  apply P026GG28IncomingDeck.incoming_deck_linear_injective n hn
  have h : fderiv ℝ (Geometry.GG02.Incoming809.actual958AmbientCLE n a) z =
      fderiv ℝ (Geometry.GG02.Incoming809.actual958AmbientCLE n b) z := same.fderiv_eq
  simpa only [ContinuousLinearEquiv.fderiv] using h

#print axioms outgoing_positive_iterate_unique
#print axioms incoming_deck_germ_unique
end P026GG28CapFreeness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
