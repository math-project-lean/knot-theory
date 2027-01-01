import Incoming733MetricSupport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

open SourceActualIncomingGlobalMetric001 SourceActualIncomingBallDensity001 SourceActualIncomingBallNative001
open SourceCornerChartMeasure SourceChartMetricDensity
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

theorem incoming733_physical_open_positive (hS : S.GeometryConditions) (hn : 0<n)
    (U : Set incomingCapBall) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < incomingActualPhysicalMeasure x d S hn U := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨a,ha⟩ := incomingNativeBallMap_surjective n hn y
  have hp := incoming733_metric_open_positive x d n S hS hn
    ((incomingNativeBallMap n) ⁻¹' U) (hU.preimage (incomingNativeBallMap n).continuous)
    ⟨a,by simpa only [Set.mem_preimage,ha] using hy⟩
  change 0 < (((n : ℝ≥0∞)⁻¹) • Measure.map (incomingNativeBallMap n)
    (incomingActualMetricVolume x d S hn)) U
  rw [Measure.smul_apply,Measure.map_apply (incomingNativeBallMap n).continuous.measurable hU.measurableSet]
  apply bot_lt_iff_ne_bot.mpr
  exact mul_ne_zero (by simp) (ne_of_gt hp)

theorem attachment733_incoming_open_positive (hS : S.GeometryConditions) (hn : 0<n)
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : incomingCapBall)
    (ha : leftInclusion (actualTwoCapOverlap x d S.completion) (Sum.inr a) ∈ U) :
    0 < actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) U := by
  rw [actualIncomingMeasureOnX_apply]
  exact incoming733_physical_open_positive x d n S hS hn _
    (hU.preimage ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).continuous.comp continuous_inr))
    ⟨a,ha⟩

theorem attachment733_mu_incoming_open_positive (hS : S.GeometryConditions) (hn : 0<n)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hmu : mu.restrict (actualMeasureIncoming x d S.completion)=
      actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : incomingCapBall)
    (ha : leftInclusion (actualTwoCapOverlap x d S.completion) (Sum.inr a) ∈ U) : 0 < mu U := by
  have hp := attachment733_incoming_open_positive x d n S hS hn U hU a ha
  rw [←hmu,Measure.restrict_apply hU.measurableSet] at hp
  exact hp.trans_le (measure_mono inter_subset_left)
#print axioms incoming733_physical_open_positive
#print axioms attachment733_incoming_open_positive
#print axioms attachment733_mu_incoming_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
