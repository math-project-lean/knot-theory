import KnotHolonomy.MatrixRiley
import KnotHolonomy.ConcreteLongitude

/-! The constructed Riley root satisfies the actual complex matrix relator. -/
namespace KnotHolonomy
noncomputable section

lemma diagonalMeridian_ne_zero (t : ℝ) : diagonalMeridian t ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [diagonalMeridian, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero] at hr
  simp only [diagonalMeridian, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
    zero_mul, mul_zero, one_mul, zero_add, add_zero] at hi
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma diagonalMeridian_trace_parameter (t : ℝ) :
    (diagonalMeridian t + (diagonalMeridian t)⁻¹) ^ 2 =
      ((4 * Real.cos t ^ 2 : ℝ) : ℂ) := by
  rw [diagonalMeridian_inv]
  unfold diagonalMeridian
  push_cast
  ring

/-- No scalar relator is assumed: the concrete inverse-coordinate root supplies it. -/
theorem concreteRiley_matrix_relation (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    let M := diagonalMeridian t
    let y : ℝ := 2 * Real.cos ((concretePhaseModel m hm).u t / (m : ℝ))
    rileyMatrixA M M⁻¹ * (rileyMatrixWord m M M⁻¹ (y : ℂ)) ^ m =
      (rileyMatrixWord m M M⁻¹ (y : ℂ)) ^ m * rileyMatrixB M M⁻¹ (y : ℂ) := by
  dsimp only
  apply (riley_complex_matrix_relation_iff m hm _ _ _ _
    (mul_inv_cancel₀ (diagonalMeridian_ne_zero t)) (diagonalMeridian_trace_parameter t)).mpr
  exact concretePhaseModel_riley_root m hm t ht

end
end KnotHolonomy