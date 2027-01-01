import P015OutgoingRegularSmooth
import P015SameWitnessCylinder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open KnotHolonomy.Dots.SharedGeometry
open GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Actual two-slot boundary restriction on the entire original GG25 carrier. -/
theorem outgoingBoundaryMetric_pullback
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    outgoingBoundaryMetric x d n hn g =
      smoothTensorPullback (modelWithCornersSelf ℝ (Fin 3 → ℝ))
        (modelWithCornersEuclideanHalfSpace 4)
        (fun y : OutgoingBoundary x d n => y.val.1) g := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let I := modelWithCornersEuclideanHalfSpace 4
  let H := outgoingBoundaryHomeomorph x d n hn
  have h := smoothTensorPullback_comp J J I H.symm
    (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) g
    ((outgoingBoundaryHomeomorph_symm_smooth x d n hn).mdifferentiable (by simp))
    ((actualBoundary_inclusion_smooth x d n hn).mdifferentiable (by simp))
  have heq : (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) ∘ H.symm =
      (fun y : OutgoingBoundary x d n => y.val.1) := by
    funext y
    exact GG40OriginalCollar.gc01ActualBoundaryOriginalGG25Homeomorph_symm_cap x d n hn y
  rw [heq] at h
  rw [← h]
  funext y
  ext u v
  change originalBoundaryMetric x d n hn g (H.symm y) u v =
    originalBoundaryMetric x d n hn g (H.symm y)
      (mfderiv J J H.symm y u) (mfderiv J J H.symm y v)
  rw [outgoingBoundaryHomeomorph_symm_tangent]
  rfl

theorem outgoingRegularBoundaryMetric_pullback
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    (fun y : outgoingRegularBoundaryOpen x d n => outgoingBoundaryMetric x d n hn g y.val) =
      smoothTensorPullback (modelWithCornersSelf ℝ (Fin 3 → ℝ))
        (modelWithCornersEuclideanHalfSpace 4)
        (fun y : outgoingRegularBoundaryOpen x d n => y.val.val.1) g := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI := capFilledChartedSpace x d n hn
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let I := modelWithCornersEuclideanHalfSpace 4
  have h := smoothTensorPullback_comp J J I
    (Subtype.val : outgoingRegularBoundaryOpen x d n → OutgoingBoundary x d n)
    (fun y : OutgoingBoundary x d n => y.val.1) g
    ((contMDiff_subtype_val (I:=J) (n:=∞)).mdifferentiable (by simp))
    ((outgoingBoundary_cap_smooth x d n hn).mdifferentiable (by simp))
  rw [← outgoingBoundaryMetric_pullback x d n hn g] at h
  change _ = smoothTensorPullback J I
    ((fun y : OutgoingBoundary x d n => y.val.1) ∘
      (Subtype.val : outgoingRegularBoundaryOpen x d n → OutgoingBoundary x d n)) g
  rw [← h]
  funext y
  ext u v
  change outgoingBoundaryMetric x d n hn g y.val u v =
    outgoingBoundaryMetric x d n hn g y.val
      (mfderiv J J Subtype.val y u) (mfderiv J J Subtype.val y v)
  rw [GC01.openSubtype_mfderiv_identity]
  rfl

#print axioms outgoingBoundaryMetric_pullback
#print axioms outgoingRegularBoundaryMetric_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
