import KnotHolonomy.Dots.Development.SphereIntegration.TubeJacobianAlgebra

/-! Exact Gram determinants for an outward unit normal followed by three
actual tangent vectors. This records the square of the signed ambient
Jacobian without assuming any model-space metric identification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Matrix
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

/-- Actual Euclidean Gram matrix of four ambient vectors. -/
def ambientFourGram (V : Fin 4 → E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ⟪V i, V j⟫_ℝ

/-- Actual induced three-dimensional Gram matrix after the first vector. -/
def ambientTangentGram (V : Fin 4 → E4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ⟪V i.succ, V j.succ⟫_ℝ

theorem ambientFourGram_eq_mul_transpose (V : Fin 4 → E4) :
    ambientFourGram V = tubeAmbientRows V * (tubeAmbientRows V)ᵀ := by
  ext i j
  simp [ambientFourGram, tubeAmbientRows, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

theorem ambientFourGram_det (V : Fin 4 → E4) :
    (ambientFourGram V).det = (tubeAmbientRows V).det ^ 2 := by
  rw [ambientFourGram_eq_mul_transpose, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- A genuine unit normal and genuine orthogonality remove exactly one unit
Gram block, leaving the three-dimensional induced tangent determinant. -/
theorem ambientFourGram_det_unit_normal (V : Fin 4 → E4)
    (hunit : ⟪V 0, V 0⟫_ℝ = 1) (horth : ∀ i : Fin 3, ⟪V 0, V i.succ⟫_ℝ = 0) :
    (ambientFourGram V).det = (ambientTangentGram V).det := by
  have hrow (j : Fin 4) : ambientFourGram V 0 j = if j = 0 then 1 else 0 := by
    fin_cases j
    · exact hunit
    · exact horth 0
    · exact horth 1
    · exact horth 2
  rw [Matrix.det_succ_row_zero]
  simp only [hrow]
  simp
  rfl

/-- Squared actual ambient Jacobian equals the actual tangent Gram determinant. -/
theorem ambientRows_det_sq_eq_tangentGram (V : Fin 4 → E4)
    (hunit : ⟪V 0, V 0⟫_ℝ = 1) (horth : ∀ i : Fin 3, ⟪V 0, V i.succ⟫_ℝ = 0) :
    (tubeAmbientRows V).det ^ 2 = (ambientTangentGram V).det := by
  rw [← ambientFourGram_det, ambientFourGram_det_unit_normal V hunit horth]

end KnotHolonomy.Dots.Development.SphereIntegration
