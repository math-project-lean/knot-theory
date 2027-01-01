import JetOperator
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Basic

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 900000

theorem radial_taylor (f : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ))
    (hU : IsOpen U) (h0 : 0 ∈ U) (hConv : Convex ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    (n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ z ∈ U, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ M)
    (x : Fin 4 → ℝ) (hx : x ∈ U) :
    |f x - ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _ => x)| ≤
      M * ∑ j, |x j| ^ (n + 1) := by
  let p := ∑ k ∈ Finset.range (n + 1),
    (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _ => x)
  let D (t : ℝ) := iteratedFDeriv ℝ (n + 1) f (t • x) (fun _ => x)
  let r (t : ℝ) := (1 - t) ^ n * D t
  have hSegment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ U := by
    simpa only [sub_zero, zero_add] using hConv.add_smul_sub_mem h0 hx ht
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (n + 1) f ((0 : Fin 4 → ℝ) + t • x) := by
    rw [zero_add]
    exact (hf.contDiffAt (hU.mem_nhds (hSegment t ht))).of_le (by simp)
  have hTaylor : f x = p + (n.factorial : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, r t) := by
    simpa only [zero_add, smul_eq_mul, p, r, D] using
      map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := (0 : Fin 4 → ℝ))
        (y := x) (n := n) hPoint
  have hDirection (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖D t‖ ≤ M * ‖x‖ ^ (n + 1) := by
    calc
      ‖D t‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ * ∏ _ : Fin (n + 1), ‖x‖ :=
        (iteratedFDeriv ℝ (n + 1) f (t • x)).le_opNorm (fun _ => x)
      _ = ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ * ‖x‖ ^ (n + 1) := by simp
      _ ≤ M * ‖x‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hBound _ (hSegment t ht)) (pow_nonneg (norm_nonneg x) _)
  have hIntegrand (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖r t‖ ≤ M * ‖x‖ ^ (n + 1) := by
    rw [uIoc_of_le zero_le_one] at ht
    have hPow : ‖(1 - t) ^ n‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1.le) n).trans_eq
        (one_pow n)
    change ‖(1 - t) ^ n * D t‖ ≤ M * ‖x‖ ^ (n + 1)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hPow (norm_nonneg (D t))).trans
      (by simpa only [one_mul] using hDirection t ⟨ht.1.le, ht.2⟩)
  have hInt : |∫ t in (0 : ℝ)..1, r t| ≤ M * ‖x‖ ^ (n + 1) := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := r) hIntegrand
  have hFacPos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hFacOne : 1 ≤ (n.factorial : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos n))
  have hInv : (n.factorial : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hFacPos).2 (by simpa only [one_mul] using hFacOne)
  have hRemainder : f x - p = (n.factorial : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, r t) := by
    rw [hTaylor, add_sub_cancel_left]
  have hNorm : |f x - p| ≤ M * ‖x‖ ^ (n + 1) := by
    rw [hRemainder, abs_mul, abs_of_nonneg (inv_nonneg.mpr hFacPos.le)]
    exact (mul_le_mul_of_nonneg_right hInv (abs_nonneg _)).trans
      (by simpa only [one_mul] using hInt)
  obtain ⟨j, hjMem, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => ‖x i‖)
      Finset.univ_nonempty
  have hPi : ‖x‖ ≤ ‖x j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg (x j))).2 (fun i => hj i (Finset.mem_univ i))
  have hPowers : ‖x‖ ^ (n + 1) ≤ ∑ i, |x i| ^ (n + 1) := by
    calc
      ‖x‖ ^ (n + 1) ≤ |x j| ^ (n + 1) := by
        simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg x) hPi (n + 1)
      _ ≤ ∑ i, |x i| ^ (n + 1) :=
        Finset.single_le_sum (fun i _ => pow_nonneg (abs_nonneg (x i)) _) hjMem
  exact hNorm.trans (mul_le_mul_of_nonneg_left hPowers hM)

#print axioms radial_taylor

end Knot036.Gaussian
end
