import KnotHolonomy.ChebyshevWronskian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse


/-! Positivity and monotonicity above the largest normalized Chebyshev root. -/

namespace KnotHolonomy

/-- Every lower normalized Chebyshev polynomial is positive in the chamber
    above the largest root of S_(m-1). Indices are integers, matching RileyAlgebra. -/
theorem chebyshevS_pos_of_index_lt {m k : ℤ} (hm : 2 ≤ m)
    (hk : 0 ≤ k) (hkm : k < m) {y : ℝ}
    (hyl : 2 * Real.cos (Real.pi / (m : ℝ)) < y) (hyr : y < 2) :
    0 < chebyshevS k y := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkmR : (k : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (show k + 1 ≤ m by omega)
  let α : ℝ := Real.pi / (m : ℝ)
  let θ : ℝ := Real.arccos (y / 2)
  have hαpos : 0 < α := div_pos Real.pi_pos hmpos
  have hαpi : α ≤ Real.pi := by
    apply (div_le_iff₀ hmpos).2
    nlinarith [Real.pi_pos]
  have hcos : Real.cos α < y / 2 := by dsimp [α]; linarith
  have hyhalf₀ : -1 ≤ y / 2 := (Real.neg_one_le_cos α).trans hcos.le
  have hyhalf₁ : y / 2 ≤ 1 := by linarith
  have hθpos : 0 < θ := Real.arccos_pos.mpr (by linarith)
  have hθα : θ < α := by
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos α) hcos hyhalf₁
    rwa [Real.arccos_cos hαpos.le hαpi] at h
  have hθpi : θ < Real.pi := hθα.trans_le hαpi
  have hmθ : (m : ℝ) * θ < Real.pi := by
    have h := (lt_div_iff₀ hmpos).mp hθα
    nlinarith only [h]
  have hkθpos : 0 < ((k : ℝ) + 1) * θ := mul_pos (by linarith) hθpos
  have hkθpi : ((k : ℝ) + 1) * θ < Real.pi :=
    (mul_le_mul_of_nonneg_right hkmR hθpos.le).trans_lt hmθ
  have hycos : 2 * Real.cos θ = y := by
    dsimp [θ]
    rw [Real.cos_arccos hyhalf₀ hyhalf₁]
    ring
  have hs := Polynomial.Chebyshev.S_two_mul_real_cos θ k
  rw [hycos] at hs
  change chebyshevS k y * Real.sin θ = Real.sin (((k : ℝ) + 1) * θ) at hs
  have hprod : 0 < chebyshevS k y * Real.sin θ := by
    rw [hs]
    exact Real.sin_pos_of_pos_of_lt_pi hkθpos hkθpi
  exact pos_of_mul_pos_left hprod
    (Real.sin_pos_of_pos_of_lt_pi hθpos hθpi).le

/-- Conversion without an Invertible instance for 2. -/
theorem chebyshevS_eq_U_half (n : ℤ) (y : ℝ) :
    chebyshevS n y = (Polynomial.Chebyshev.U ℝ n).eval (y / 2) := by
  change (Polynomial.Chebyshev.S ℝ n).eval y = _
  rw [← Polynomial.Chebyshev.S_comp_two_mul_X ℝ n, Polynomial.eval_comp]
  congr 1
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring

/-- Markov/Chebyshev derivative bound supplies the sharp S bound,
    including both endpoints, for every positive integer index m. -/
theorem abs_chebyshevS_pred_le {m : ℤ} (hm : 1 ≤ m) {y : ℝ}
    (hyl : -2 ≤ y) (hyr : y ≤ 2) :
    |chebyshevS (m - 1) y| ≤ (m : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hx : |y / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le m 1 hx
  simp only [Function.iterate_one, Polynomial.Chebyshev.T_derivative_eq_U,
    Polynomial.eval_mul, Polynomial.eval_intCast,
    Polynomial.Chebyshev.U_eval_one, Int.cast_sub, Int.cast_one,
    sub_add_cancel] at hb
  rw [abs_mul, abs_of_pos hmpos] at hb
  rw [← chebyshevS_eq_U_half (m - 1) y] at hb
  exact (mul_le_mul_iff_right₀ hmpos).mp hb



theorem chebyshevS_pos_of_index_lt_le_two {m k : ℤ} (hm : 2 ≤ m)
    (hk : 0 ≤ k) (hkm : k < m) {y : ℝ}
    (hyl : 2 * Real.cos (Real.pi / (m : ℝ)) < y) (hyr : y ≤ 2) :
    0 < chebyshevS k y := by
  rcases hyr.eq_or_lt with h | h
  · rw [h, chebyshevS_at_two]
    have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · exact chebyshevS_pos_of_index_lt hm hk hkm hyl h

theorem chebyshevS_deriv_pos_above_largestRoot (m : ℕ) (hm : 2 ≤ m)
    {y : ℝ} (hyl : 2 * Real.cos (Real.pi / (m : ℝ)) < y) (hyr : y ≤ 2) :
    0 < deriv (chebyshevS ((m : ℤ) - 1)) y := by
  rw [(chebyshevS_hasDerivAt ((m : ℤ) - 1) y).deriv]
  have hi : ((m - 2 : ℕ) : ℤ) + 1 = (m : ℤ) - 1 := by omega
  rw [← hi]
  apply chebyshevS_derivative_pos_of_prefix_pos
  intro k hk
  apply chebyshevS_pos_of_index_lt_le_two (m := (m : ℤ)) (by omega)
    (by omega) (by omega)
  · simpa only [Int.cast_natCast] using hyl
  · exact hyr

theorem chebyshevS_strictMonoOn_above_largestRoot (m : ℕ) (hm : 2 ≤ m) :
    StrictMonoOn (chebyshevS ((m : ℤ) - 1))
      (Set.Ioc (2 * Real.cos (Real.pi / (m : ℝ))) 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro y hy
    exact (chebyshevS_hasDerivAt ((m : ℤ) - 1) y).continuousAt.continuousWithinAt
  · intro y hy
    have hy' := interior_subset hy
    exact chebyshevS_deriv_pos_above_largestRoot m hm hy'.1 hy'.2

theorem rileyH_strictAntiOn_above_largestRoot (m : ℕ) (hm : 2 ≤ m) :
    StrictAntiOn (rileyH (m : ℤ))
      (Set.Ioo (2 * Real.cos (Real.pi / (m : ℝ))) 2) := by
  have hi : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  rw [← hi]
  apply rileyH_strictAntiOn (m - 1) (convex_Ioo _ _)
  intro y hy
  apply mul_ne_zero (sub_ne_zero.mpr hy.2.ne)
  apply ne_of_gt
  apply chebyshevS_pos_of_index_lt (m := (m : ℤ)) (by omega) (by omega) (by omega)
  · simpa only [Int.cast_natCast] using hy.1
  · exact hy.2

end KnotHolonomy


