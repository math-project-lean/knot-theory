import P015OutgoingRawTranslationParameters
import P015OutgoingAcceptedLiftIsometry
import P015OutgoingTranslationPartial

set_option maxHeartbeats 8000000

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
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open GG41OutgoingRegularMetric

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) (c : ℝ)

/-- Open-subtype restriction does not change the actual cap tangent vector. -/
theorem outgoing_openSubtype_metric_readback
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (f : CapFilledCarrier x d n → CapFilledCarrier x d n)
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (a : U) (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ f a.val →
    smoothTensorPullback (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (fun b : U => f b.val) g =
    smoothTensorPullback (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (Subtype.val : U → CapFilledCarrier x d n) g →
    g (f a.val)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a.val u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a.val v) = g a.val u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hf hm
  have h := congrArg (fun T => T a u v) hm
  change g (f a.val)
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) (fun b : U => f b.val) a u)
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) (fun b : U => f b.val) a v) =
      g a.val
        (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) Subtype.val a u)
        (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) Subtype.val a v) at h
  have hi := ((contMDiff_subtype_val (I := modelWithCornersEuclideanHalfSpace 4)
    (U := U) (n := ∞)) a).mdifferentiableAt (by simp)
  have hd := mfderiv_comp a (hf.mdifferentiableAt (by simp)) hi
  rw [GC01.openSubtype_mfderiv_identity] at hd h
  have hdu : mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (fun b : U => f b.val) a u =
      mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a.val u :=
    congrArg (fun A => A u) hd
  have hdv : mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (fun b : U => f b.val) a v =
      mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a.val v :=
    congrArg (fun A => A v) hd
  exact (congrArg₂ (fun u v => g (f a.val) u v) hdu hdv).symm.trans h

#print axioms outgoing_openSubtype_metric_readback

include hS

/-- The literal all-sheet cap translation pulls the SAME selected cap metric
back to itself on the entire accepted regular source, in both derivative slots. -/
theorem outgoingCapRawTranslation_regular_metric :
    letI := capFilledChartedSpace x d n hn
    smoothTensorPullback (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (fun a : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c =>
        (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c
          (outgoingShiftRegularToShift x d n hn B.gamma B.gamma_lt_width.le c a)).val) B.g =
    smoothTensorPullback (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (Subtype.val : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c → CapFilledCarrier x d n) B.g := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  exact outgoingAcceptedLifts_affine_metric x d n hn (modelWithCornersEuclideanHalfSpace 4)
    S hS B.gamma B.g
    (outgoingRawTranslationParameter₀ x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₁ x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₀_regular x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₁_regular x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₀_smooth x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₁_smooth x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₀_lt x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₁_lt x d n hn B.gamma B.gamma_lt_width.le c)
    c (outgoingRawTranslationParameter_boundary x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter_time x d n hn B.gamma B.gamma_lt_width.le c)
    _ _ (outgoingRawTranslationParameter₀_physical x d n hn B.gamma B.gamma_lt_width.le c)
    (outgoingRawTranslationParameter₁_physical x d n hn B.gamma B.gamma_lt_width.le c)
    contMDiff_subtype_val (outgoingCapRawTranslation_regular_smooth x d n hn B.gamma B.gamma_lt_width.le c)
    B.physical.2.2.2.1 B.gX B.restrictions

theorem outgoingCapRawTranslation_regular_metric_apply
    (a : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c) (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    let f := fun a : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c =>
      (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c
        (outgoingShiftRegularToShift x d n hn B.gamma B.gamma_lt_width.le c a)).val
    B.g (f a)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a v) =
      B.g a.val u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro f
  have h := congrArg (fun T => T a u v)
    (outgoingCapRawTranslation_regular_metric x d n S hn anchor B hS c)
  change B.g (f a)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a v) =
      B.g a.val
        (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) Subtype.val a u)
        (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) Subtype.val a v) at h
  rw [GC01.openSubtype_mfderiv_identity] at h
  exact h

omit hS in
theorem outgoingCapRawTranslationPartial_regular_smoothAt
    (a₀ : outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le c)
    (a : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀) a.val := by
  letI := capFilledChartedSpace x d n hn
  exact contMDiffAt_subtype_iff.mp
    ((outgoingCapRawTranslationPartial_regular_smooth x d n hn B.gamma B.gamma_lt_width.le c a₀) a)

theorem outgoingCapRawTranslationPartial_regular_metric_apply
    (a₀ : outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le c)
    (a : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c) (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    let f := outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀
    B.g (f a.val)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a.val u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a.val v) =
      B.g a.val u v := by
  letI := capFilledChartedSpace x d n hn
  intro f
  apply outgoing_openSubtype_metric_readback x d n hn
    (outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c) f B.g a u v
  · exact outgoingCapRawTranslationPartial_regular_smoothAt x d n S hn anchor B c a₀ a
  · have heq : (fun a : outgoingShiftRegularCapOpen x d n hn B.gamma B.gamma_lt_width.le c => f a.val) =
        (fun a => (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c
          (outgoingShiftRegularToShift x d n hn B.gamma B.gamma_lt_width.le c a)).val) :=
      funext (fun a => outgoingCapRawTranslationPartial_apply x d n hn B.gamma B.gamma_lt_width.le c a₀
        (outgoingShiftRegularToShift x d n hn B.gamma B.gamma_lt_width.le c a))
    rw [heq]
    exact outgoingCapRawTranslation_regular_metric x d n S hn anchor B hS c

#print axioms outgoingCapRawTranslation_regular_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
