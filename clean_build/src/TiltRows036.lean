import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

namespace Knot036.Tail

open scoped BigOperators RealInnerProductSpace

theorem tilt_rows (a b : Fin 4 → ℂ) (w : ℝ) (hw : 0 ≤ w) (u v : ℝ) :
    0 ≤ w * (∑ j, inner ℝ (a j) (a j)) ∧
      2 * u * v * (w * ∑ j, inner ℝ (a j) (b j)) ≤
        u ^ 2 * (w * ∑ j, inner ℝ (a j) (a j)) +
          v ^ 2 * (w * ∑ j, inner ℝ (b j) (b j)) := by
  constructor
  · apply mul_nonneg hw
    exact Finset.sum_nonneg (fun j _ ↦ by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg ‖a j‖)
  · have hPoint (j : Fin 4) :
        2 * u * v * inner ℝ (a j) (b j) ≤
          u ^ 2 * inner ℝ (a j) (a j) + v ^ 2 * inner ℝ (b j) (b j) := by
      have hPos := sq_nonneg ‖u • a j - v • b j‖
      rw [← real_inner_self_eq_norm_sq] at hPos
      have hComm : inner ℝ (b j) (a j) = inner ℝ (a j) (b j) := real_inner_comm _ _
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hComm] at hPos
      nlinarith only [hPos]
    have hSum : (∑ j, 2 * u * v * inner ℝ (a j) (b j)) ≤
        ∑ j, (u ^ 2 * inner ℝ (a j) (a j) + v ^ 2 * inner ℝ (b j) (b j)) :=
      Finset.sum_le_sum (fun j _ ↦ hPoint j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
    calc
      _ = w * (2 * u * v * ∑ j, inner ℝ (a j) (b j)) := by ring
      _ ≤ w * (u ^ 2 * (∑ j, inner ℝ (a j) (a j)) +
          v ^ 2 * (∑ j, inner ℝ (b j) (b j))) := mul_le_mul_of_nonneg_left hSum hw
      _ = _ := by ring

theorem tilt_rows_deriv (a b : Fin 4 → ℝ → ℂ) (da db : Fin 4 → ℂ)
    (s r t w : ℝ) (ha : ∀ j, HasDerivAt (a j) (da j) (s + t))
    (hb : ∀ j, HasDerivAt (b j) (db j) (r - t)) :
    HasDerivAt (fun x ↦ w * ∑ j, inner ℝ (a j (s + x)) (b j (r - x)))
      (w * ((∑ j, inner ℝ (da j) (b j (r - t))) -
        ∑ j, inner ℝ (a j (s + t)) (db j))) t := by
  have hTimeA : HasDerivAt (fun x : ℝ ↦ s + x) 1 t :=
    (hasDerivAt_id' t).const_add s
  have hTimeB : HasDerivAt (fun x : ℝ ↦ r - x) (-1) t :=
    (hasDerivAt_id' t).const_sub r
  have hOne (j : Fin 4) :
      HasDerivAt (fun x ↦ inner ℝ (a j (s + x)) (b j (r - x)))
        (inner ℝ (da j) (b j (r - t)) - inner ℝ (a j (s + t)) (db j)) t := by
    have hLeft : HasDerivAt (fun x ↦ a j (s + x)) (da j) t := by
      simpa only [Function.comp_def, one_smul] using (ha j).scomp t hTimeA
    have hRight : HasDerivAt (fun x ↦ b j (r - x)) (-db j) t := by
      simpa only [Function.comp_def, neg_one_smul] using (hb j).scomp t hTimeB
    have hRead :
        inner ℝ (a j (s + t)) (-db j) + inner ℝ (da j) (b j (r - t)) =
          inner ℝ (da j) (b j (r - t)) - inner ℝ (a j (s + t)) (db j) := by
      rw [inner_neg_right]
      ring
    have he := HasDerivAt.inner (𝕜 := ℝ) hLeft hRight
    rw [hRead] at he
    exact he
  have hSum : HasDerivAt (fun x ↦ ∑ j, inner ℝ (a j (s + x)) (b j (r - x)))
      (∑ j, (inner ℝ (da j) (b j (r - t)) - inner ℝ (a j (s + t)) (db j))) t :=
    HasDerivAt.fun_sum (fun j _ ↦ hOne j)
  rw [Finset.sum_sub_distrib] at hSum
  exact HasDerivAt.const_mul w hSum

#print axioms tilt_rows
#print axioms tilt_rows_deriv

end Knot036.Tail
end
