import ChartPulse
import GaussianPanel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500

open Set Topology
open scoped BigOperators

namespace Knot036.Chart

def radial (t : ℝ) (x : Plane) : ℝ :=
  Real.exp (-(∑ i : Fin 4, (x i / Real.sqrt t) ^ 2) / 16)

private theorem radial_norm (t : ℝ) (ht : 0 < t) (x : Plane) :
    radial t x = Real.exp (-‖x‖ ^ 2 / (16 * t)) := by
  have hNorm : ‖x‖ ^ 2 = ∑ i : Fin 4, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [radial]
  apply congrArg Real.exp
  simp only [div_pow, Real.sq_sqrt ht.le, ← Finset.sum_div, hNorm]
  field_simp [ht.ne'] <;> ring


theorem move_decay (K : Set Plane) (hk : IsCompact K) (R : Plane → Frame4)
    (hr : ContinuousOn (fun y => (R y).toContinuousLinearMap) K)
    (F : Kernel) (β : ℝ → ℝ) (hβ : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ β t)
    (h0 : ∀ t, 0 < t → ∀ y ∉ K, ∀ z, F t y z = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ K, ∀ x : Plane,
      ‖F t y (y + R y x)‖ ≤ M * β t / t ^ 2 * radial t x) :
    Decays F β := by
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hr
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let c : ℝ := 1 / (16 * C ^ 2)
  have hc : 0 < c := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hC 2))
  refine ⟨c, M, hc, hM, fun t ht y z => ?_⟩
  have hCoef : 0 ≤ M * β t / t ^ 2 := div_nonneg (mul_nonneg hM (hβ t ht)) (sq_nonneg t)
  by_cases hy : y ∈ K
  · let x := (R y).symm (z - y)
    have hx : R y x = z - y := (R y).apply_symm_apply (z - y)
    have hShift : y + R y x = z := by
      rw [hx]
      abel
    have hNorm : ‖z - y‖ ≤ C * ‖x‖ := by
      rw [← hx]
      exact ((R y).toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((hB y hy).trans (le_max_left _ _)) (norm_nonneg x))
    have hSquare : ‖z - y‖ ^ 2 / C ^ 2 ≤ ‖x‖ ^ 2 := by
      apply (div_le_iff₀ (pow_pos hC 2)).mpr
      simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    have hGaussian : radial t x ≤ bell c t y z := by
      rw [radial_norm t ht.1 x, bell]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -(‖z - y‖ ^ 2 / C ^ 2) / (16 * t) :=
          div_le_div_of_nonneg_right (neg_le_neg hSquare) (mul_nonneg (by norm_num) ht.1.le)
        _ = _ := by dsimp [c]; field_simp [hC.ne', ht.1.ne'] <;> ring
    calc
      ‖F t y z‖ = ‖F t y (y + R y x)‖ := congrArg (fun p : Plane => ‖F t y p‖) hShift.symm
      _ ≤ M * β t / t ^ 2 * radial t x := h t ht y hy x
      _ ≤ M * β t / t ^ 2 * bell c t y z := mul_le_mul_of_nonneg_left hGaussian hCoef
  · rw [h0 t ht.1 y hy z, norm_zero]
    exact mul_nonneg hCoef (bell_pos c t y z).le

theorem volumeFactor_continuous (R : Plane → Frame4) (K : Set Plane)
    (hr : ContinuousOn (fun y => (R y).toContinuousLinearMap) K) :
    ContinuousOn (fun y => volumeFactor (R y)) K := by
  have hd : ContinuousOn (fun y => (R y).toContinuousLinearMap.det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hr
  exact (continuous_abs.comp_continuousOn hd).inv₀ (fun y _ =>
    abs_ne_zero.mpr ((R y).toLinearEquiv.isUnit_det'.ne_zero))

#print axioms radial
#print axioms move_decay
#print axioms volumeFactor_continuous


end Knot036.Chart
end
