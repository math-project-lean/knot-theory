import KnotHolonomy.ProofContracts20261013.ClassicalSpectral
import KnotHolonomy.ProofExecution20261018.Task0302ActualGaussFourValue

/-!
# Exact actual-surface Alexander determinant model

The accepted four original Gauss entries determine the literal determinant
A - z Aᵀ. Its value equals the original written polynomial, without a unit or
sign normalization. This module proves only AlexanderModelIdentificationGoal.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261020.Task0305AlexanderModelIdentification
open KnotHolonomy.ProofContracts20261013.Classical

/-- Evaluate the determinant of the unchanged actual Gauss matrix, using the
accepted actual four-entry producer and the literal two-by-two determinant. -/
theorem actualSurfaceAlexanderValue_eq_written (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (z : ℂ) : actualSurfaceAlexanderValue m hm z = writtenAlexanderValue m z := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue.actualGaussFour_goal m hm h2
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
    (actualGaussMatrixZ m hm i j : ℂ) - z * (actualGaussMatrixZ m hm j i : ℂ)
  calc
    actualSurfaceAlexanderValue m hm z = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
      Matrix.det_fin_two M
    _ = writtenAlexanderValue m z := by
      simp only [M, writtenAlexanderValue, h00, h01, h10, h11]
      push_cast
      ring

/-- The exact original first Alexander output, with no pairing hypothesis. -/
theorem alexanderModelIdentification_goal : AlexanderModelIdentificationGoal := by
  intro m hm h2 z
  exact actualSurfaceAlexanderValue_eq_written m hm h2 z

end KnotHolonomy.ProofExecution20261020.Task0305AlexanderModelIdentification