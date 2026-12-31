import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationExtension
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisOrientationExtension
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
universe u

/-- The actual top form transforms by the determinant of the same L. -/
theorem same_actual_orientation_in_linear_axes_keeps_the_literal_determinant
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q) (L : Model 4 ≃L[ℝ] Model 4),
      ASDGeometry.orientationForm G q
        (fun i : Fin 4 => e (L (EuclideanSpace.single i (1 : ℝ)))) =
      LinearMap.det L.toLinearEquiv.toLinearMap * ASDGeometry.orientationForm G q
        (fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e L
  let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let form : (Model 4) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (ASDGeometry.orientationForm G q).toAlternatingMap.compLinearMap e.toLinearEquiv.toLinearMap
  have h := congrArg (fun A : (Model 4) [⋀^Fin 4]→ₗ[ℝ] ℝ =>
      A (L.toLinearEquiv.toLinearMap ∘ basis)) (form.eq_smul_basis_det basis)
  simp only [AlternatingMap.smul_apply,smul_eq_mul,Module.Basis.det_comp,
    Module.Basis.det_self,mul_one] at h
  change ASDGeometry.orientationForm G q
    (fun i : Fin 4 => e (L (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
    ASDGeometry.orientationForm G q
      (fun i : Fin 4 => e (EuclideanSpace.basisFun (Fin 4) ℝ i)) *
      LinearMap.det L.toLinearEquiv.toLinearMap at h
  simpa only [EuclideanSpace.basisFun_apply,mul_comm] using h

private theorem sign_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (if 0 < a * b then (1 : ℝ) else -1) =
      (if 0 < a then (1 : ℝ) else -1) * (if 0 < b then (1 : ℝ) else -1) := by
  rcases lt_or_gt_of_ne ha with hA | hA
  · rcases lt_or_gt_of_ne hb with hB | hB
    · norm_num [not_lt.mpr hA.le,not_lt.mpr hB.le,mul_pos_of_neg_of_neg hA hB]
    · norm_num [not_lt.mpr hA.le,hB,not_lt.mpr (mul_neg_of_neg_of_pos hA hB).le]
  · rcases lt_or_gt_of_ne hb with hB | hB
    · norm_num [hA,not_lt.mpr hB.le,not_lt.mpr (mul_neg_of_pos_of_neg hA hB).le]
    · norm_num [hA,hB,mul_pos hA hB]

/-- The original full-axis orientation extension transports to the retained
linear normalization. Its sign is multiplied by sign(det L); L is unchanged. -/
theorem same_original_affine_full_axis_hodge_sign_has_its_constant_smooth_extension
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (center : Model 4)
    (hCenter : ASDGeometry.normalProjection center = 0)
    (radius : ℝ) (hRadius : 0 < radius)
    (hBall : Metric.ball center radius ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (L : Model 4 ≃L[ℝ] Model 4) :
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧ epsilon ^ 2 = 1 ∧
      ContDiff ℝ ∞ (fun _ : Model 4 => epsilon) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ Metric.ball center radius →
        (if 0 < ASDGeometry.orientationForm S.completion
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨epsilon,hEpsilon,hSquare,hSmooth,hSign⟩ :=
    same_original_full_axis_hodge_sign_has_its_constant_smooth_extension
      S hGeom s center hCenter radius hRadius hBall
  let d := LinearMap.det L.toLinearEquiv.toLinearMap
  let sign : ℝ := if 0 < d then 1 else -1
  have hDet : d ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  have hSignChoice : sign = 1 ∨ sign = -1 := by
    by_cases hd : 0 < d <;> simp [sign,hd]
  have hSignSquare : sign ^ 2 = 1 := by
    rcases hSignChoice with h | h <;> rw [h] <;> norm_num
  refine ⟨sign * epsilon,?_,?_,contDiff_const,?_⟩
  · rcases hSignChoice with h | h <;> rcases hEpsilon with hE | hE <;>
      rw [h,hE] <;> norm_num
  · rw [mul_pow,hSignSquare,hSquare,mul_one]
  · intro z hz
    let C := S.atlas.charts s
    let q := ASDAdjoint.coverPoint nu C.chart z
    let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
    have hNonzero : ASDGeometry.orientationForm S.completion q
        (fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))) ≠ 0 :=
      OriginalASDRegularSourcePRO002HigherHodgeFrame.same_physical_orientation_nonzero_in_any_axes
        S.completion q e
    have hOrientation := same_actual_orientation_in_linear_axes_keeps_the_literal_determinant
      S.completion q e L
    change (if 0 < ASDGeometry.orientationForm S.completion q
      (fun i : Fin 4 => e (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = _
    rw [hOrientation,sign_mul _ _ hDet hNonzero]
    change sign * (if 0 < ASDGeometry.orientationForm S.completion q
      (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
        (EuclideanSpace.single i (1 : ℝ))) then (1 : ℝ) else -1) = _
    rw [hSign z hz]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
