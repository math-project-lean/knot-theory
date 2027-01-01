import SwingSquare036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace Knot036.Tail

open MeasureTheory
open Set
open scoped BigOperators

theorem four_swing (t T : ℝ) (ht : 0 ≤ t) (htT : t ≤ T)
    (b : Fin 4 → ℝ → ℂ) (v : Fin 4 → ℝ → ℂ) (A : ℝ → ℝ)
    (hv : ∀ j, ContinuousOn (v j) (Icc 0 t)) (ha : ContinuousOn A (Icc 0 t))
    (hd : ∀ j, ∀ s ∈ Icc 0 t, HasDerivAt (b j) (v j s) s)
    (hle : ∀ j, ∀ s ∈ Icc 0 t, ‖v j s‖ ^ 2 ≤ 2 * A s) :
    (∑ j, ‖b j 0‖ ^ 2) ≤
      2 * (∑ j, ‖b j t‖ ^ 2) + 16 * T * (∫ s in Icc (0 : ℝ) t, A s) := by
  let I : ℝ := ∫ s in Icc (0 : ℝ) t, A s
  have hI : 0 ≤ I := by
    apply setIntegral_nonneg measurableSet_Icc
    intro s hs
    linarith only [hle 0 s hs, sq_nonneg ‖v 0 s‖]
  have hOne (j : Fin 4) : ‖b j 0‖ ^ 2 ≤ 2 * ‖b j t‖ ^ 2 + 4 * T * I := by
    have hFTC : (∫ s in Icc (0 : ℝ) t, v j s) = b j t - b j 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hd j s (by simpa only [uIcc_of_le ht] using hs))
        ((hv j).intervalIntegrable_of_Icc ht)
    have hStart : b j 0 = b j t + ∫ s in Icc (0 : ℝ) t, -v j s := by
      rw [integral_neg, hFTC]
      ring
    have hBound : (∫ s in Icc (0 : ℝ) t, ‖v j s‖ ^ 2) ≤ 2 * I := by
      change _ ≤ 2 * (∫ s in Icc (0 : ℝ) t, A s)
      rw [← integral_const_mul]
      exact setIntegral_mono_on
        (((hv j).norm.pow 2).integrableOn_compact isCompact_Icc)
        ((ha.integrableOn_compact isCompact_Icc).const_mul 2)
        measurableSet_Icc (hle j)
    have hSwing := swing_square t ht (b j t) (fun s ↦ -v j s) (hv j).neg
    simp only [norm_neg] at hSwing
    rw [← hStart] at hSwing
    calc
      _ ≤ 2 * ‖b j t‖ ^ 2 + 2 * t * (∫ s in Icc (0 : ℝ) t, ‖v j s‖ ^ 2) := hSwing
      _ ≤ 2 * ‖b j t‖ ^ 2 + 2 * t * (2 * I) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hBound (mul_nonneg (by norm_num) ht))
      _ = 2 * ‖b j t‖ ^ 2 + 4 * t * I := by ring
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT (by norm_num)) hI)
  calc
    _ ≤ ∑ j, (2 * ‖b j t‖ ^ 2 + 4 * T * I) := Finset.sum_le_sum (fun j _ ↦ hOne j)
    _ = 2 * (∑ j, ‖b j t‖ ^ 2) + 16 * T * I := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] <;> ring
    _ = _ := rfl

#print axioms four_swing

end Knot036.Tail
end
