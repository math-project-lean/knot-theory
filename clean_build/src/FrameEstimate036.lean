import ComplexBall036
import CapFrames036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

namespace Knot036.Tail

open Set
open Knot036.Chart
open scoped ContDiff BigOperators

/-- A linear functional is controlled by its values on the four frame vectors
and the operator norm of the inverse frame. -/
theorem frame_estimate (R : Frame4) (L : Plane →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ 16 * ‖R.symm.toContinuousLinearMap‖ ^ 2 *
      ∑ j, ‖L (frameVector R j)‖ ^ 2 := by
  let A := R.symm.toContinuousLinearMap
  let S : ℝ := ∑ j, ‖L (frameVector R j)‖ ^ 2
  let m := Real.sqrt S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hEach (j : Fin 4) : ‖L (frameVector R j)‖ ≤ m := by
    apply (sq_le_sq₀ (norm_nonneg _) hm).mp
    change ‖L (frameVector R j)‖ ^ 2 ≤ (Real.sqrt S) ^ 2
    rw [Real.sq_sqrt hS]
    exact Finset.single_le_sum (f := fun i => ‖L (frameVector R i)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hCoordinate (v : Plane) (j : Fin 4) : ‖(R.symm v) j‖ ≤ ‖A‖ * ‖v‖ := by
    have h : ‖(R.symm v) j‖ ≤ ‖R.symm v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => ‖(R.symm v) i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact h.trans (A.le_opNorm v)
  have hBasis (v : Plane) : (∑ j, (R.symm v) j • frameVector R j) = v := by
    have hSum : (∑ j : Fin 4, (R.symm v) j • unit j) = R.symm v := by
      simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (R.symm v)
    simpa only [map_sum, map_smul, frameVector, R.apply_symm_apply] using congrArg R hSum
  have hOp : ‖L‖ ≤ 4 * ‖A‖ * m := by
    refine L.opNorm_le_bound (by positivity) (fun v ↦ ?_)
    calc
      ‖L v‖ = ‖L (∑ j, (R.symm v) j • frameVector R j)‖ :=
        congrArg (fun w : Plane ↦ ‖L w‖) (hBasis v).symm
      _ = ‖∑ j, (R.symm v) j • L (frameVector R j)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ j, ‖(R.symm v) j • L (frameVector R j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, (‖A‖ * ‖v‖) * m := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul (hCoordinate v j) (hEach j) (norm_nonneg _) (by positivity)
      _ = (4 * ‖A‖ * m) * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul] <;> ring
  calc
    ‖L‖ ^ 2 ≤ (4 * ‖A‖ * m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hOp 2
    _ = 16 * ‖A‖ ^ 2 * S := by simp only [m, mul_pow, Real.sq_sqrt hS] <;> ring

/-- On a compact set, the lower bound of the frame on unit vectors is
positive, giving a uniform estimate for all linear functionals. -/
theorem uniform_frame_estimate {U : Set Plane} (R : Plane → Frame4)
    (hr : ContDiffOn ℝ ∞ (frameMap R) U) (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ L : Plane →L[ℝ] ℂ,
      ‖L‖ ^ 2 ≤ C * ∑ j, ‖L (frameVector (R z) j)‖ ^ 2 := by
  let S := Metric.sphere (0 : Plane) 1
  let Q (p : Plane × Plane) := ‖R p.1 p.2‖
  have hProduct : IsCompact (K ×ˢ S) := hK.prod (isCompact_sphere _ _)
  have hR : ContinuousOn (fun p : Plane × Plane ↦ frameMap R p.1) (K ×ˢ S) :=
    hr.continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ hU hp.1)
  have hQ : ContinuousOn Q (K ×ˢ S) := (hR.clm_apply continuous_snd.continuousOn).norm
  have hPositive (p : Plane × Plane) (hp : p ∈ K ×ˢ S) : 0 < Q p := by
    have hNorm : ‖p.2‖ = 1 := by
      have hDist := Metric.mem_sphere.mp hp.2
      rwa [dist_zero_right] at hDist
    have hNonzero : p.2 ≠ 0 := fun he ↦ by simpa [he] using hNorm
    change 0 < ‖R p.1 p.2‖
    apply norm_pos_iff.mpr
    intro he
    exact hNonzero ((R p.1).injective (he.trans (map_zero (R p.1)).symm))
  obtain ⟨m, hm, hMin⟩ := hProduct.exists_forall_le' hQ hPositive
  have hLower (z : Plane) (hz : z ∈ K) (v : Plane) : m * ‖v‖ ≤ ‖R z v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Plane := ‖v‖⁻¹ • v
    have hwNorm : ‖w‖ = 1 := by
      change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    have hw : w ∈ S := Metric.mem_sphere.mpr (by rw [dist_zero_right, hwNorm])
    have hvw : ‖v‖ • w = v := by
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hScale : ‖R z v‖ = ‖v‖ * Q (z, w) := by
      calc
        _ = ‖R z (‖v‖ • w)‖ := congrArg (fun y : Plane ↦ ‖R z y‖) hvw.symm
        _ = _ := by rw [map_smul, norm_smul, Real.norm_of_nonneg hn.le]
    rw [hScale, mul_comm m]
    exact mul_le_mul_of_nonneg_left (hMin (z, w) ⟨hz, hw⟩) (norm_nonneg _)
  have hInverse (z : Plane) (hz : z ∈ K) : ‖(R z).symm.toContinuousLinearMap‖ ≤ m⁻¹ := by
    refine ((R z).symm.toContinuousLinearMap).opNorm_le_bound (inv_nonneg.mpr hm.le) (fun v ↦ ?_)
    change ‖(R z).symm v‖ ≤ m⁻¹ * ‖v‖
    have hBound := hLower z hz ((R z).symm v)
    rw [(R z).apply_symm_apply] at hBound
    rw [mul_comm m⁻¹, ← div_eq_mul_inv]
    exact (le_div_iff₀ hm).2 (by simpa only [mul_comm] using hBound)
  refine ⟨16 * (m⁻¹) ^ 2, by positivity, fun z hz L ↦ ?_⟩
  refine (frame_estimate (R z) L).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hInverse z hz) 2) (by norm_num)
  · exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

#print axioms frame_estimate
#print axioms uniform_frame_estimate

end Knot036.Tail
