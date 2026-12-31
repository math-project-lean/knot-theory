import KnotHolonomy.Dots.Development.SphereIntegration.NativeDeterminantDerivative

/-! Exact finite matrix trace identity for moving coordinate frames. -/
noncomputable section
open scoped Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration

/-- Rows of the derivative of the selected frame coefficient vector. -/
def frameDerivativeRows (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i l => B i j l

/-- The actual coordinate Lie-bracket matrix once the native product rule has been proved. -/
def frameBracketMatrix (C : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (∑ i : Fin 3, C j i • B i) - C * frameDerivativeRows B j

theorem frameBracketMatrix_apply (C : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (j k l : Fin 3) :
    frameBracketMatrix C B j k l =
      (∑ i : Fin 3, C j i * B i k l) - ∑ i : Fin 3, C k i * B i j l := by
  simp [frameBracketMatrix, frameDerivativeRows, Matrix.mul_apply, Matrix.sum_apply]

/-- Tracing the exact coordinate bracket against the inverse frame produces the determinant-trace term. -/
theorem frameBracketMatrix_trace (C P : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (hPC : P * C = 1) (j : Fin 3) :
    Matrix.trace (P * frameBracketMatrix C B j) =
      (∑ i : Fin 3, C j i * Matrix.trace (P * B i)) - ∑ i : Fin 3, B i j i := by
  rw [frameBracketMatrix, Matrix.mul_sub, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← Matrix.mul_assoc, hPC, Matrix.one_mul]
  rfl

/-- The density product rule and differentiated determinant relation identify the correction as minus bracket trace. -/
theorem frame_density_divergence_trace (D : ℝ) (hD : D ≠ 0)
    (dD : Fin 3 → ℝ) (C P : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (hPC : P * C = 1)
    (hd : ∀ i, dD i = -D * Matrix.trace (P * B i)) (j : Fin 3) :
    D⁻¹ * (∑ i : Fin 3, (dD i * C j i + D * B i j i)) =
      -Matrix.trace (P * frameBracketMatrix C B j) := by
  rw [frameBracketMatrix_trace C P B hPC]
  simp only [hd, Finset.sum_add_distrib]
  have hfirst (i : Fin 3) : D⁻¹ * (-D * Matrix.trace (P * B i) * C j i) =
      -(C j i * Matrix.trace (P * B i)) := by field_simp
  have hsecond (i : Fin 3) : D⁻¹ * (D * B i j i) = B i j i := by
    rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  rw [mul_add]
  simp only [Finset.mul_sum, hfirst, hsecond, Finset.sum_neg_distrib]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
