import P015DenseSmoothTensorEquality
import P015ProductTensorContinuity
import P015OutgoingAcceptedSmoothTransfer
import P015OutgoingTranslationRegularLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open GG41Product

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d)

include hn in
theorem outgoingAcceptedProductCap_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingAcceptedProductCap x d n β hβb) := by
  have ht : Topology.IsOpenEmbedding (outgoingSmallTimeToAttachment x d β hβb) := by
    apply Topology.IsOpenEmbedding.of_comp _ (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal
    exact (outgoingSmallTime β).isOpen.isOpenEmbedding_subtypeVal
  exact (outgoingFilledCapCollarOpen x d n).isOpen.isOpenEmbedding_subtypeVal.comp
    ((outgoingFullCapHomeomorph x d n hn).isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.id.prodMap ht))

theorem outgoingAcceptedProductCap_regular_iff
    (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    outgoingAcceptedProductCap x d n β hβb z ∈ range (capCoverInclusion x d n) ↔
      z.1 ∈ outgoingRegularBoundaryOpen x d n := by
  rw [outgoingCap_regular_iff]
  change (capBranchedProjection x d n
      (outgoingFullProductMap x d n (z.1,outgoingSmallTimeToAttachment x d β hβb z.2)).val.2).val
        ∉ _ ↔ _
  rw [(outgoingFullProductMap x d n (z.1,outgoingSmallTimeToAttachment x d β hβb z.2)).property,
    outgoingFullProductMap_parameter]
  exact not_congr (capInteriorCollar_divisor_iff x d
    (capAttachmentParameter x d (z.1.val.2,outgoingSmallTimeToAttachment x d β hβb z.2)))

include hn hβb in
theorem outgoingAccepted_regular_dense :
    Dense {z : OutgoingBoundary x d n × outgoingSmallTime β | z.1∈outgoingRegularBoundaryOpen x d n} := by
  have h := (outgoingCap_regular_dense x d n).preimage
    (outgoingAcceptedProductCap_isOpenEmbedding x d n hn β hβb).isOpenMap
  have he : (outgoingAcceptedProductCap x d n β hβb) ⁻¹' range (capCoverInclusion x d n) =
      {z : OutgoingBoundary x d n × outgoingSmallTime β | z.1∈outgoingRegularBoundaryOpen x d n} := by
    ext z
    exact outgoingAcceptedProductCap_regular_iff x d n β hβb z
  exact he ▸ h

def outgoingAcceptedRegularInclusion
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) :
    OutgoingBoundary x d n × outgoingSmallTime β := (z.1.val,z.2)

theorem outgoingAcceptedRegularInclusion_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel OutgoingNativeProductModel ∞
      (outgoingAcceptedRegularInclusion x d n β) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (contMDiff_subtype_val (U := outgoingRegularBoundaryOpen x d n)).prodMap contMDiff_id

theorem outgoingAcceptedRegularInclusion_derivative
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) (v : Model) :
    letI := outgoingBoundaryChartedSpace x d n hn
    mfderiv OutgoingNativeProductModel OutgoingNativeProductModel
      (outgoingAcceptedRegularInclusion x d n β) z v = v := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  change mfderiv OutgoingNativeProductModel OutgoingNativeProductModel
    (Prod.map (Subtype.val : outgoingRegularBoundaryOpen x d n → OutgoingBoundary x d n) id) z v = v
  rw [mfderiv_prodMap ((contMDiff_subtype_val (n := ∞) (U := outgoingRegularBoundaryOpen x d n) z.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id,GC01.openSubtype_mfderiv_identity,mfderiv_id]
  rfl

/-- The actual accepted pullback identity on the original regular product
extends to every normal-axis point by native smoothness and proved density. -/
theorem outgoingAcceptedProduct_pullback_of_regular
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hsy : ∀ a u v, g a u v = g a v u) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := outgoingBoundary_smoothAtlas x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        g z.proj z.snd z.snd) →
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) →
    (∀ (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) (u v : Model),
      smoothTensorPullback OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
        (fun z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β =>
          outgoingAcceptedProductCap x d n β hβb (z.1.val,z.2)) g z u v =
        productForm (outgoingBoundaryMetric x d n hn g z.1.val) u v) →
    smoothTensorPullback OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
      (outgoingAcceptedProductCap x d n β hβb) g =
        (fun z : OutgoingBoundary x d n × outgoingSmallTime β =>
          productForm (outgoingBoundaryMetric x d n hn g z.1)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  intro hq hF hreg
  apply continuous_symmetricTensor_eq_of_dense OutgoingNativeProductModel
    (R := {z : OutgoingBoundary x d n × outgoingSmallTime β | z.1∈outgoingRegularBoundaryOpen x d n})
  · exact smoothTensorPullback_symmetric OutgoingNativeProductModel
      (modelWithCornersEuclideanHalfSpace 4) _ g hsy
  · intro z u v
    exact productForm_symm _ (originalBoundaryMetric_symmetric x d n hn g hsy _) u v
  · exact (smoothTensorPullback_quadratic_smooth OutgoingNativeProductModel
      (modelWithCornersEuclideanHalfSpace 4) _ hF g hq).continuous
  · exact rawProductTensor_quadratic_continuous (outgoingSmallTime β)
      (outgoingBoundaryMetric x d n hn g)
      (outgoingBoundaryMetric_quadratic_smooth x d n hn g hq).continuous
  · exact outgoingAccepted_regular_dense x d n hn β hβb
  · intro z hz u v
    let a : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β := (⟨z.1,hz⟩,z.2)
    have hi := outgoingAcceptedRegularInclusion_smooth x d n hn β
    have hdu := mfderiv_comp_apply a ((hF z).mdifferentiableAt (by simp))
      ((hi a).mdifferentiableAt (by simp)) u
    have hdv := mfderiv_comp_apply a ((hF z).mdifferentiableAt (by simp))
      ((hi a).mdifferentiableAt (by simp)) v
    rw [outgoingAcceptedRegularInclusion_derivative] at hdu hdv
    have h := hreg a u v
    change g (outgoingAcceptedProductCap x d n β hβb z)
      (mfderiv OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
        (outgoingAcceptedProductCap x d n β hβb ∘ outgoingAcceptedRegularInclusion x d n β) a u)
      (mfderiv OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
        (outgoingAcceptedProductCap x d n β hβb ∘ outgoingAcceptedRegularInclusion x d n β) a v) =
      productForm (outgoingBoundaryMetric x d n hn g z.1) u v at h
    exact (congrArg₂ (fun u v => g (outgoingAcceptedProductCap x d n β hβb z) u v) hdu hdv).symm.trans h

#print axioms outgoingAcceptedProduct_pullback_of_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
