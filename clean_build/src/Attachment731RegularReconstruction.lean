import Attachment731RetainedRegularSupport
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


def attachment731RegularMeasure
    (mu : Measure (ActualTwoCapAttachment x d S.completion)) :
    Measure (ActualTwoCapComplement x d S.completion) :=
  Measure.comap (Subtype.val : ActualTwoCapComplement x d S.completion →
    ActualTwoCapAttachment x d S.completion) mu

theorem attachment731_regular_image_mass
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (B : Set (ActualTwoCapComplement x d S.completion)) :
    attachment731RegularMeasure x d n S mu B =
      mu ((Subtype.val : ActualTwoCapComplement x d S.completion →
        ActualTwoCapAttachment x d S.completion) '' B) := by
  exact (actualTwoCapComplementOpen x d S.completion).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply mu B

theorem attachment731_regular_reconstruction
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hz : mu (actualTwoCapDivisor x d S.completion)=0) :
    Measure.map (Subtype.val : ActualTwoCapComplement x d S.completion →
      ActualTwoCapAttachment x d S.completion) (attachment731RegularMeasure x d n S mu)=mu := by
  have emb : MeasurableEmbedding (Subtype.val : ActualTwoCapComplement x d S.completion →
      ActualTwoCapAttachment x d S.completion) :=
    (actualTwoCapComplementOpen x d S.completion).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hae : ∀ᵐ z ∂mu, z ∈ (actualTwoCapComplementOpen x d S.completion : Set _) := by
    change ∀ᵐ z ∂mu, z ∉ actualTwoCapDivisor x d S.completion
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
  have hr := Measure.restrict_eq_self_of_ae_mem hae
  have hmap : Measure.map (Subtype.val : ActualTwoCapComplement x d S.completion →
      ActualTwoCapAttachment x d S.completion) (attachment731RegularMeasure x d n S mu) =
      mu.restrict (actualTwoCapComplementOpen x d S.completion : Set _) := by
    have ran : range (Subtype.val : ActualTwoCapComplement x d S.completion →
        ActualTwoCapAttachment x d S.completion) = (actualTwoCapComplementOpen x d S.completion : Set _) := by
      ext z
      constructor
      · rintro ⟨q,rfl⟩
        exact q.property
      · intro hz
        exact ⟨⟨z,hz⟩,rfl⟩
    exact (emb.map_comap mu).trans (congrArg (fun A => mu.restrict A) ran)
  exact hmap.trans hr

#print axioms attachment731RegularMeasure
#print axioms attachment731_regular_image_mass
#print axioms attachment731_regular_reconstruction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
