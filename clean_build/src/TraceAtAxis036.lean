import SpinPotential036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

open Gaussian
open Matrix

private theorem reflection_rot (c s : ℝ) : reflection * rot c s = rot c s * reflection := by
  have hDiag :
      reflection * Matrix.diagonal ![1, 1, c, c] =
        Matrix.diagonal ![1, 1, c, c] * reflection := by
    simp only [reflection, Matrix.diagonal_mul_diagonal]
    apply congrArg (Matrix.diagonal : (Fin 4 → ℝ) → Spin)
    funext i
    exact mul_comm _ _
  have hT : Gaussian.T 3 = Gaussian.P 3 := rfl
  have hP : reflection * Gaussian.P 3 = Gaussian.P 3 * reflection := by
    simpa only [hT] using reflection_commutes_T 3
  simp only [rot, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hDiag, hP]

private theorem trace_rotation_reflection (c s : ℝ) (L : Hue) (M : Band) :
    Matrix.trace ((rot c s ⊗ₖ L) * reflectAction M) = Matrix.trace ((rot c s ⊗ₖ L) * M) := by
  let A : Band := rot c s ⊗ₖ L
  have hComm : reflectBand * A = A * reflectBand := by
    simp only [A, reflectBand, ← Matrix.mul_kronecker_mul, one_mul, mul_one, reflection_rot]
  have hSq : reflectBand * reflectBand = 1 := by
    rw [reflectBand, ← Matrix.mul_kronecker_mul, reflect_sq, one_mul, Matrix.one_kronecker_one]
  have hConj : reflectBand * A * reflectBand = A := by
    rw [hComm, mul_assoc, hSq, mul_one]
  change Matrix.trace (A * (reflectBand * M * reflectBand)) = Matrix.trace (A * M)
  calc
    _ = Matrix.trace (((A * reflectBand) * M) * reflectBand) := by simp only [mul_assoc]
    _ = Matrix.trace (reflectBand * ((A * reflectBand) * M)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((reflectBand * A * reflectBand) * M) := by simp only [mul_assoc]
    _ = _ := by rw [hConj]

private theorem neutral_trace (A B C : Spin) :
    Matrix.trace ((A ⊗ₖ (1 : Hue)) * ((B ⊗ₖ (1 : Hue)) - (C ⊗ₖ (1 : Hue)))) =
      Matrix.trace (A * (B - C)) * (Fintype.card (Fin 3) : ℝ) := by
  have hDiff : (B ⊗ₖ (1 : Hue)) - (C ⊗ₖ (1 : Hue)) = (B - C) ⊗ₖ (1 : Hue) := by
    apply Matrix.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, sub_mul]
  rw [hDiff, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one, Matrix.trace_one]

theorem absolute_spin_trace (R : CurvatureArray) (F : Fin 6 → Hue) (L : Hue) (c s : ℝ)
    (hsym : ∀ p q, R p q = R q p) (hB : R 0 3 + R 1 4 + R 2 5 = 0) :
    Matrix.trace ((rot c s ⊗ₖ L) *
      (reflectAction ((baseTarget R ⊗ₖ (1 : Hue)) + ∑ p, V p ⊗ₖ F p) -
        ((baseSource R ⊗ₖ (1 : Hue)) - ∑ p, U p ⊗ₖ F p))) =
      2 * (1 - c) * (R 0 0 + R 0 3) * L.trace + (-4 * s) * Matrix.trace (L * F 0) := by
  let A : Band := rot c s ⊗ₖ L
  let B : Band := (baseTarget R ⊗ₖ (1 : Hue)) + ∑ p, V p ⊗ₖ F p
  let C : Band := (baseSource R ⊗ₖ (1 : Hue)) - ∑ p, U p ⊗ₖ F p
  let bare : ℝ := Matrix.trace ((rot c s ⊗ₖ (1 : Hue)) *
    ((baseTarget R ⊗ₖ (1 : Hue)) - (baseSource R ⊗ₖ (1 : Hue))))
  have hBare : bare = 2 * (1 - c) * (R 0 0 + R 0 3) * (Fintype.card (Fin 3) : ℝ) := by
    dsimp only [bare]
    rw [neutral_trace, trace_rot_base_difference R c s hsym hB]
  have hReflection :
      Matrix.trace (A * (reflectAction B - C)) = Matrix.trace (A * (B - C)) := by
    simp only [mul_sub, Matrix.trace_sub, A, trace_rotation_reflection]
  change Matrix.trace (A * (reflectAction B - C)) = _
  calc
    _ = Matrix.trace (A * (B - C)) := hReflection
    _ = spinTerm R c s L F + bare := by
      change _ = Matrix.trace (A * (B - C)) - bare + bare
      rw [sub_add_cancel]
    _ = _ := by
      rw [spinTerm_eq R c s L F hsym hB, hBare]
      ring

theorem absolute_triangle_trace (R : CurvatureArray) (L Z : Hue) (c s : ℝ) :
    Matrix.trace ((rot c s ⊗ₖ L) *
      ((((∑ q, R 3 q • Gaussian.P q) ⊗ₖ (1 : Hue)) + (1 : Spin) ⊗ₖ Z) -
        (((∑ q, R 3 q • Gaussian.T q) ⊗ₖ (1 : Hue)) + (1 : Spin) ⊗ₖ Z))) =
      2 * s * R 3 0 * L.trace := by
  let C₁ : Spin := ∑ q, R 3 q • Gaussian.P q
  let C₂ : Spin := ∑ q, R 3 q • Gaussian.T q
  let bare : ℝ := Matrix.trace ((rot c s ⊗ₖ (1 : Hue)) *
    ((C₁ ⊗ₖ (1 : Hue)) - (C₂ ⊗ₖ (1 : Hue))))
  have hBare : bare = 2 * s * R 3 0 * (Fintype.card (Fin 3) : ℝ) := by
    dsimp only [bare, C₁, C₂]
    rw [neutral_trace, trace_rot_normal_difference]
  let m : ℝ := Matrix.trace ((rot c s ⊗ₖ L) *
    (((C₁ ⊗ₖ (1 : Hue)) + (1 : Spin) ⊗ₖ Z) -
      ((C₂ ⊗ₖ (1 : Hue)) + (1 : Spin) ⊗ₖ Z)))
  change m = _
  calc
    _ = triangleTerm R c s L Z + bare := by
      change m = m - bare + bare
      rw [sub_add_cancel]
    _ = _ := by
      rw [triangleTerm_eq, hBare]
      ring

#print axioms absolute_spin_trace
#print axioms absolute_triangle_trace

end Knot036.Chart
