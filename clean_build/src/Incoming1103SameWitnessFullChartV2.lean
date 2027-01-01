import Incoming1090NativeQ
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

open Incoming809

/-- Exact incoming GG09 normalization for the caller's GG08 witness.
No new choice of metric, atlas, physical measure, or GC10 partition. -/
theorem selected1103_incoming_same_witness_full_chart (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hIn : mu.restrict (actualMeasureIncoming x d S.completion) =
      actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))
    (i : Fin D.charts.finite.size) (center : incomingCapBall)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inl center)) :
    let O := (D.charts.chart i).projection '' (D.charts.chart i).domain
    O = actualMeasureIncoming x d S.completion ∧
      (actualNormalizedChartGram x d n S hn g D M i).restrict O = mu.restrict O := by
  have ci : D.charts.chart i = incoming949Chart x d n S hn center := by
    simp only [GG06Data.chart, hi, Geometry.GG02.NormalizedFamily809.normalized809Family]
  have hO : (D.charts.chart i).projection '' (D.charts.chart i).domain =
      actualMeasureIncoming x d S.completion := by
    rw [ci]
    exact incoming949_chart_whole_piece x d n S hn center
  have norm : incoming1089SelectedGram x d n S hn g D M i center =
      incomingActualPhysicalMeasure x d S hn := by
    change (n : ℝ≥0∞)⁻¹ • Measure.map (incomingNativeBallMap n)
      (Measure.map (incoming863InverseChart center)
        (((volume : Measure E4).restrict (D.charts.chart i).domain).withDensity
          (gg09_1048GramDensity (M.metric.tensor i)))) = _
    rw [← GG09Incoming1053.selected_actual_metric_volume x d n S hn g D M i center hi,
      ← GG09Incoming1053.original_normalized_measure x d n S hn]
  have hQ : actualNormalizedChartGram x d n S hn g D M i =
      mu.restrict (actualMeasureIncoming x d S.completion) := by
    rw [incoming1090_native_Q_readback x d n S hn g D M i center hi, norm, hIn]
  dsimp only
  refine ⟨hO, ?_⟩
  rw [hQ, hO, Measure.restrict_restrict_of_subset (Set.Subset.rfl)]

#print axioms selected1103_incoming_same_witness_full_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306
