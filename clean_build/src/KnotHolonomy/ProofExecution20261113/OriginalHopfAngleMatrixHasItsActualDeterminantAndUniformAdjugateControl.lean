import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Matrix
set_option maxHeartbeats 18500000

namespace KnotHolonomy.ProofExecution20261113.OriginalHopfAngleMatrixHasItsActualDeterminantAndUniformAdjugateControl

private theorem minor_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (D : ℝ)
    (hD : 0 ≤ D) (h : ∀ i j, |A i j| ≤ D) (i j : Fin 3) :
    |A.adjugate i j| ≤ D * D + D * D := by
  have hp (a b c d : Fin 3) : |A a b * A c d| ≤ D * D := by
    rw [abs_mul]
    exact mul_le_mul (h a b) (h c d) (abs_nonneg _) hD
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix (n := 2), abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, Matrix.det_fin_two, sub_eq_add_neg]
  simp only [Matrix.submatrix_apply]
  refine (abs_add_le _ _).trans (add_le_add (hp _ _ _ _) ?_)
  rw [abs_neg]
  exact hp _ _ _ _

theorem the_actual_frequency_scaled_hopf_matrix_has_negative_twice_the_cover_determinant_and_uniform_minor_control_on_each_interior_strip :
  ∀ ν : ℕ,
    let L := fun (t : ℝ) (z : ℂ) =>
      (!![0, 2 * z.re, 2 * z.im;
          -1, -z.im / t, z.re / t;
          -(ν : ℝ), (ν : ℝ) * z.im / (1 - t), -(ν : ℝ) * z.re / (1 - t)] :
        Matrix (Fin 3) (Fin 3) ℝ)
    (∀ (t : ℝ) (z : ℂ), 0 < t → t < 1 → Complex.normSq z = t * (1 - t) →
      (L t z).det = -2 * (ν : ℝ)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (z : ℂ), δ ≤ t → t ≤ 1 - δ → Complex.normSq z = t * (1 - t) →
      ∀ (P : Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ), 0 ≤ B → (∀ i j, |P.adjugate i j| ≤ B) →
      ∀ i j, |(L t z * P).adjugate i j| ≤ C * B := by
  intro ν L
  constructor
  · intro t z ht ht₁ hz
    have hs : 0 < 1 - t := sub_pos.mpr ht₁
    calc
      (L t z).det = -2 * (ν : ℝ) * Complex.normSq z / (t * (1 - t)) := by
        rw [Matrix.det_fin_three, Complex.normSq_apply]
        simp [L]
        field_simp
        ring
      _ = _ := by rw [hz, mul_div_cancel_right₀ _ (mul_pos ht hs).ne']
  intro δ hδ
  have hn : 0 ≤ (ν : ℝ) := Nat.cast_nonneg _
  have hd : 0 ≤ 1 / δ := by positivity
  have hnd : 0 ≤ (ν : ℝ) / δ := by positivity
  let D := 2 + (ν : ℝ) + 1 / δ + (ν : ℝ) / δ
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨3 * (D * D + D * D), by positivity, ?_⟩
  intro t z ht ht₁ hz P B hB hP i j
  have hs : δ ≤ 1 - t := by linarith
  have hz₁ : ‖z‖ ≤ 1 := by
    have hh := (Complex.sq_norm z).trans hz
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hr := (Complex.abs_re_le_norm z).trans hz₁
  have hi := (Complex.abs_im_le_norm z).trans hz₁
  have htwo (x : ℝ) (hx : |x| ≤ 1) : |2 * x| ≤ D := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold D
    linarith
  have hdiv (x : ℝ) (hx : |x| ≤ 1) : |x / t| ≤ D := by
    rw [abs_div, abs_of_pos (hδ.trans_le ht)]
    exact (div_le_div₀ zero_le_one hx hδ ht).trans (by unfold D; linarith)
  have hfreq (a x : ℝ) (ha : |a| = (ν : ℝ)) (hx : |x| ≤ 1) :
      |a * x / (1 - t)| ≤ D := by
    rw [abs_div, abs_mul, ha, abs_of_pos (hδ.trans_le hs)]
    have hb : (ν : ℝ) * |x| ≤ (ν : ℝ) := (mul_le_mul_of_nonneg_left hx hn).trans_eq (mul_one _)
    exact (div_le_div₀ hn hb hδ hs).trans (by unfold D; linarith)
  have hL : ∀ a b, |L t z a b| ≤ D := by
    intro a b
    fin_cases a <;> fin_cases b
    · change |(0 : ℝ)| ≤ D
      rwa [abs_zero]
    · exact htwo z.re hr
    · exact htwo z.im hi
    · change |(-1 : ℝ)| ≤ D
      rw [abs_neg, abs_one]
      unfold D
      linarith
    · exact hdiv (-z.im) (by rw [abs_neg]; exact hi)
    · exact hdiv z.re hr
    · change |-(ν : ℝ)| ≤ D
      rw [abs_neg, abs_of_nonneg hn]
      unfold D
      linarith
    · exact hfreq (ν : ℝ) z.im (abs_of_nonneg hn) hi
    · exact hfreq (-(ν : ℝ)) z.re ((abs_neg _).trans (abs_of_nonneg hn)) hr
  rw [Matrix.adjugate_mul_distrib, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 3, B * (D * D + D * D) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hP i k) (minor_bound (L t z) D hD hL k j) (abs_nonneg _) hB
    _ = _ := by simp; ring

end KnotHolonomy.ProofExecution20261113.OriginalHopfAngleMatrixHasItsActualDeterminantAndUniformAdjugateControl
