import Attachment731RegularReconstruction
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
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))


open SourceActualOriginalNormalFiniteMeasure001


theorem attachment731_regular_fill_axis_null
    (rho : Measure (ActualTwoCapComplement x d S.completion)) :
    (Measure.map (Subtype.val : ActualTwoCapComplement x d S.completion →
      ActualTwoCapAttachment x d S.completion) rho) (actualTwoCapDivisor x d S.completion)=0 := by
  rw [Measure.map_apply continuous_subtype_val.measurable
    (actualTwoCapDivisor_isClosed x d S.completion).measurableSet]
  have pre : (Subtype.val : ActualTwoCapComplement x d S.completion →
      ActualTwoCapAttachment x d S.completion) ⁻¹' actualTwoCapDivisor x d S.completion = ∅ := by
    ext z
    exact iff_false_intro z.property
  rw [pre,measure_empty]

def attachment731RegularMeasureEquiv :
    {mu : Measure (ActualTwoCapAttachment x d S.completion) //
      mu (actualTwoCapDivisor x d S.completion)=0} ≃
    Measure (ActualTwoCapComplement x d S.completion) where
  toFun mu := attachment731RegularMeasure x d n S mu.val
  invFun rho := ⟨Measure.map Subtype.val rho,attachment731_regular_fill_axis_null x d n S rho⟩
  left_inv mu := Subtype.ext (attachment731_regular_reconstruction x d n S mu.val mu.property)
  right_inv rho := (actualTwoCapComplementOpen x d S.completion).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_map rho

theorem attachment731_regular_inclusion_measurePreserving
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hz : mu (actualTwoCapDivisor x d S.completion)=0) :
    MeasurePreserving (Subtype.val : ActualTwoCapComplement x d S.completion →
      ActualTwoCapAttachment x d S.completion) (attachment731RegularMeasure x d n S mu) mu :=
  ⟨continuous_subtype_val.measurable,attachment731_regular_reconstruction x d n S mu hz⟩

theorem attachment731_regular_extension_unique
    (mu nu : Measure (ActualTwoCapAttachment x d S.completion))
    (hm : mu (actualTwoCapDivisor x d S.completion)=0)
    (hn : nu (actualTwoCapDivisor x d S.completion)=0)
    (he : attachment731RegularMeasure x d n S mu=attachment731RegularMeasure x d n S nu) :
    mu=nu := by
  rw [← attachment731_regular_reconstruction x d n S mu hm,
    ← attachment731_regular_reconstruction x d n S nu hn,he]
#print axioms attachment731_regular_fill_axis_null
#print axioms attachment731RegularMeasureEquiv
#print axioms attachment731_regular_inclusion_measurePreserving
#print axioms attachment731_regular_extension_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
