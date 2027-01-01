import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Filter
open scoped Topology ContDiff

namespace Knot036.Two

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

theorem positive_dilation (r : ℝ) (hr : 0 < r) :
    ∃ L : E₂ ≃L[ℝ] E₂, (∀ v, L v = r • v) ∧ 0 < L.toLinearMap.det := by
  let A : E₂ →ₗ[ℝ] E₂ := r • LinearMap.id
  have hA : Function.Bijective A := by
    constructor
    · intro u v h
      change r • u = r • v at h
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using
        congrArg (fun p : E₂ => r⁻¹ • p) h
    · intro v
      refine ⟨r⁻¹ • v, ?_⟩
      change r • (r⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let L : E₂ ≃L[ℝ] E₂ := (LinearEquiv.ofBijective A hA).toContinuousLinearEquiv
  refine ⟨L, fun _ => rfl, ?_⟩
  change 0 < LinearMap.det (r • (LinearMap.id : E₂ →ₗ[ℝ] E₂))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin]
  exact pow_pos hr 2

theorem scaled_derivative (g f : E₂ → E₂) (x : E₂) (r : ℝ) (hr : 0 < r)
    (hg : ContDiffAt ℝ ∞ g x) (hi : Function.Bijective (fderiv ℝ g x))
    (he : ∀ᶠ v in 𝓝 (0 : E₂), f v = g (x + r • v)) :
    ∃ L : E₂ ≃L[ℝ] E₂, HasFDerivAt f L.toContinuousLinearMap 0 ∧
      SignType.sign L.toLinearMap.det = SignType.sign (fderiv ℝ g x).det := by
  obtain ⟨D, hD, hDet⟩ := positive_dilation r hr
  let A := fderiv ℝ g x
  let E : E₂ ≃L[ℝ] E₂ := (LinearEquiv.ofBijective A.toLinearMap hi).toContinuousLinearEquiv
  let L := D.trans E
  let P (v : E₂) : E₂ := x + D v
  have hP : HasFDerivAt P D.toContinuousLinearMap 0 :=
    D.toContinuousLinearMap.hasFDerivAt.const_add x
  have hP0 : P 0 = x := by simp only [P, map_zero, add_zero]
  have hg' : HasFDerivAt g A (P 0) := by
    rw [hP0]
    exact (hg.differentiableAt (by simp)).hasFDerivAt
  have hChain : HasFDerivAt (g ∘ P) L.toContinuousLinearMap 0 :=
    hg'.comp 0 hP
  have hGerm : f =ᶠ[𝓝 (0 : E₂)] (g ∘ P) := by
    filter_upwards [he] with v hv
    change f v = g (x + D v)
    rw [hD v]
    exact hv
  refine ⟨L, hChain.congr_of_eventuallyEq hGerm, ?_⟩
  change SignType.sign (LinearMap.det (A.toLinearMap.comp D.toLinearMap)) =
    SignType.sign A.toLinearMap.det
  rw [LinearMap.det_comp]
  rcases lt_trichotomy A.toLinearMap.det 0 with hneg | hzero | hpos
  · rw [sign_eq_neg_one_iff.mpr (mul_neg_of_neg_of_pos hneg hDet), sign_eq_neg_one_iff.mpr hneg]
  · rw [hzero, zero_mul]
  · rw [sign_eq_one_iff.mpr (mul_pos hpos hDet), sign_eq_one_iff.mpr hpos]

#print axioms positive_dilation
#print axioms scaled_derivative

end Knot036.Two

end
