import ExactR013Attachment729WholeDivisorNull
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

open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem attachment731_original_regular_open_positive (hS : S.GeometryConditions)
    (A : Set (Completion.Ambient d.disk)) (hA : IsOpen A)
    (hne : ∃ q : ASDGeometry.Complement S.completion, q.val ∈ A) :
    0 < originalAmbientPhysicalMeasure S A := by
  letI := actualMetricVolume_isOpenPosMeasure S.completion S.metricData.metric S.measure hS.volume
  rw [originalAmbientPhysicalMeasure_apply S A hA.measurableSet]
  exact (hA.preimage continuous_subtype_val).measure_pos S.measure hne

theorem attachment731_retained_regular_open_positive (hS : S.GeometryConditions)
    (gamma : ℝ) (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : retainedOriginalOpen x d S.completion gamma)
    (ha : retainedOriginalInclusion x d S.completion gamma a ∈ U)
    (areg : a.val.val ∉ range (Completion.surfaceMap d.disk)) :
    0 < actualRetainedOriginalMeasureOnX x d S gamma U := by
  rw [actualRetainedOriginalMeasureOnX_apply]
  apply attachment731_original_regular_open_positive x d n S hS
  · exact (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion gamma).isOpenMap _
      (hU.preimage (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma).continuous)
  · exact ⟨⟨a.val.val,areg⟩,a,ha,rfl⟩

theorem attachment731_mu_retained_regular_open_positive (hS : S.GeometryConditions)
    (gamma : ℝ) (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hmu : mu.restrict (range (retainedOriginalInclusion x d S.completion gamma))=
      actualRetainedOriginalMeasureOnX x d S gamma)
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : retainedOriginalOpen x d S.completion gamma)
    (ha : retainedOriginalInclusion x d S.completion gamma a ∈ U)
    (areg : a.val.val ∉ range (Completion.surfaceMap d.disk)) : 0 < mu U := by
  have hp := attachment731_retained_regular_open_positive x d n S hS gamma U hU a ha areg
  rw [← hmu,Measure.restrict_apply hU.measurableSet] at hp
  exact hp.trans_le (measure_mono Set.inter_subset_left)
#print axioms attachment731_original_regular_open_positive
#print axioms attachment731_retained_regular_open_positive
#print axioms attachment731_mu_retained_regular_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
