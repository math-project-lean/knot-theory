import ExactR013Outgoing733DownstairsSupport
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

theorem attachment733_outgoing_open_positive
    (nu : Measure ClosedBall4) (hpos : ∀ U : Set ClosedBall4, IsOpen U → U.Nonempty → 0<nu U)
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : capAttachmentBall x d)
    (ha : leftInclusion (actualTwoCapOverlap x d S.completion) (Sum.inl a) ∈ U) :
    0 < actualOutgoingMeasureOnX x d S.completion nu U := by
  rw [actualOutgoingMeasureOnX_apply]
  apply hpos
  · apply (outgoingAttachmentClosedPoint_isOpenEmbedding x d).isOpenMap
    exact hU.preimage ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).continuous.comp continuous_inl)
  · exact ⟨outgoingAttachmentClosedPoint x d a,a,ha,rfl⟩

theorem attachment733_mu_outgoing_open_positive
    (nu : Measure ClosedBall4) (hpos : ∀ U : Set ClosedBall4, IsOpen U → U.Nonempty → 0<nu U)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hmu : mu.restrict (actualMeasureOutgoing x d S.completion)=actualOutgoingMeasureOnX x d S.completion nu)
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : capAttachmentBall x d)
    (ha : leftInclusion (actualTwoCapOverlap x d S.completion) (Sum.inl a) ∈ U) : 0 < mu U := by
  have hp := attachment733_outgoing_open_positive x d n S nu hpos U hU a ha
  rw [←hmu,Measure.restrict_apply hU.measurableSet] at hp
  exact hp.trans_le (measure_mono inter_subset_left)
#print axioms attachment733_outgoing_open_positive
#print axioms attachment733_mu_outgoing_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
