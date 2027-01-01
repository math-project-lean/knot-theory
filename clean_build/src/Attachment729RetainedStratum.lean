import ExactR013Attachment729CapAxisNull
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

open SourceActualOriginalNormalFiniteMeasure001

theorem attachment729_retained_divisor_mass (gamma : ℝ) :
    actualRetainedOriginalMeasureOnX x d S gamma
      (actualTwoCapDivisor x d S.completion)=0 := by
  rw [actualRetainedOriginalMeasureOnX_apply]
  apply measure_mono_null _ (originalAmbientPhysicalMeasure_divisor_zero S)
  rintro _ ⟨a,ha,rfl⟩
  exact (actualTwoCapDivisor_right x d S.completion a.val).mp ha

theorem attachment729_retained_restriction_null (gamma : ℝ)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hmu : mu.restrict (range (retainedOriginalInclusion x d S.completion gamma))=
      actualRetainedOriginalMeasureOnX x d S gamma) :
    mu (actualTwoCapDivisor x d S.completion ∩
      range (retainedOriginalInclusion x d S.completion gamma))=0 := by
  rw [← Measure.restrict_apply'
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma).isOpen_range.measurableSet,
    hmu]
  exact attachment729_retained_divisor_mass x d n S gamma

theorem attachment729_whole_divisor_null (gamma : ℝ) (hgamma : 0<gamma)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (ho : mu (actualTwoCapDivisor x d S.completion ∩ actualMeasureOutgoing x d S.completion)=0)
    (hi : mu (actualTwoCapDivisor x d S.completion ∩ actualMeasureIncoming x d S.completion)=0)
    (hr : mu (actualTwoCapDivisor x d S.completion ∩
      range (retainedOriginalInclusion x d S.completion gamma))=0) :
    mu (actualTwoCapDivisor x d S.completion)=0 := by
  have cover : actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion ∪
      range (retainedOriginalInclusion x d S.completion gamma)=univ :=
    actualTwoCap_shrunk_three_piece_cover x d S.completion gamma hgamma
  have h := measure_union_null (measure_union_null ho hi) hr
  simpa only [← Set.inter_union_distrib_left, cover, Set.inter_univ] using h
#print axioms attachment729_retained_divisor_mass
#print axioms attachment729_retained_restriction_null
#print axioms attachment729_whole_divisor_null
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
