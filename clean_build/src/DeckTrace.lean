import DiracCurvature

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {I : Type*}

private theorem deck_sub_kronecker (A B : Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix I I ℝ) :
    (A ⊗ₖ L) - (B ⊗ₖ L) = (A - B) ⊗ₖ L := by
  ext u v
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

variable [Fintype I] [DecidableEq I]

theorem deck_curvature_trace (R B₁ B₂ : Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix I I ℝ)
    (U V : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 6 → Matrix I I ℝ) :
    Matrix.trace ((R ⊗ₖ L) *
      (((B₂ ⊗ₖ (1 : Matrix I I ℝ)) + ∑ p, V p ⊗ₖ F p) -
        ((B₁ ⊗ₖ (1 : Matrix I I ℝ)) - ∑ p, U p ⊗ₖ F p))) -
      Matrix.trace ((R ⊗ₖ (1 : Matrix I I ℝ)) *
        ((B₂ ⊗ₖ (1 : Matrix I I ℝ)) - (B₁ ⊗ₖ (1 : Matrix I I ℝ)))) =
      Matrix.trace (R * (B₂ - B₁)) * (Matrix.trace L - (Fintype.card I : ℝ)) +
        ∑ p, Matrix.trace (R * (U p + V p)) * Matrix.trace (L * F p) := by
  have hSum : (∑ p, U p ⊗ₖ F p) + (∑ p, V p ⊗ₖ F p) =
      ∑ p, (U p + V p) ⊗ₖ F p := by
    simp only [Matrix.add_kronecker, Finset.sum_add_distrib]
  have hDifference :
      ((B₂ ⊗ₖ (1 : Matrix I I ℝ)) + ∑ p, V p ⊗ₖ F p) -
        ((B₁ ⊗ₖ (1 : Matrix I I ℝ)) - ∑ p, U p ⊗ₖ F p) =
        ((B₂ - B₁) ⊗ₖ (1 : Matrix I I ℝ)) + ∑ p, (U p + V p) ⊗ₖ F p := by
    rw [← deck_sub_kronecker, ← hSum]
    abel
  rw [hDifference]
  simp only [deck_sub_kronecker, mul_add, Finset.mul_sum, Matrix.trace_add, Matrix.trace_sum,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one, Matrix.trace_one]
  ring

theorem deck_potential_trace (R C₁ C₂ : Matrix (Fin 4) (Fin 4) ℝ) (L Z : Matrix I I ℝ) :
    Matrix.trace ((R ⊗ₖ L) *
      (((C₁ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)) -
        ((C₂ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)))) -
      Matrix.trace ((R ⊗ₖ (1 : Matrix I I ℝ)) *
        ((C₁ ⊗ₖ (1 : Matrix I I ℝ)) - (C₂ ⊗ₖ (1 : Matrix I I ℝ)))) =
      Matrix.trace (R * (C₁ - C₂)) * (Matrix.trace L - (Fintype.card I : ℝ)) := by
  have hCancel :
      ((C₁ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)) -
        ((C₂ ⊗ₖ (1 : Matrix I I ℝ)) + ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Z)) =
      (C₁ ⊗ₖ (1 : Matrix I I ℝ)) - (C₂ ⊗ₖ (1 : Matrix I I ℝ)) := by
    abel
  rw [hCancel]
  simp only [deck_sub_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    mul_one, Matrix.trace_one]
  ring

#print axioms deck_curvature_trace
#print axioms deck_potential_trace

end Knot036.Gaussian

end
