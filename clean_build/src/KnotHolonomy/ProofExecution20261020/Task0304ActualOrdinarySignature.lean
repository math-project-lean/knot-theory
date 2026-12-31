import KnotHolonomy.ProofContracts20261013.ClassicalTaskContracts
import KnotHolonomy.ProofExecution20261018.Task0302ActualGaussFourValue

/-!
# The original actual-surface ordinary signature component

The original actual Gauss entries identify the actual symmetric quadratic form
with the existing written form. Its proved Mathlib inertia computes the actual
signature. No broad-witness inequality or genus conclusion is asserted here.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011.TargetGenusLower

/-- The actual Fin2 quadratic form, under exactly the original Gauss input. -/
theorem actualSurfaceOrdinaryForm_eq_written (hGauss : ActualGaussFourGoal)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    actualSurfaceOrdinaryForm m hm = writtenOrdinaryQuadraticForm m := by
  obtain ⟨h00, h01, h10, h11⟩ := hGauss m hm h2
  have hmatrix : actualSurfaceOrdinaryMatrix m hm = writtenOrdinaryMatrix m := by
    rw [writtenOrdinaryMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · change (actualGaussMatrixZ m hm 0 0 : ℝ) + (actualGaussMatrixZ m hm 0 0 : ℝ) =
        -2 * (m : ℝ)
      simp only [h00]
      push_cast
      ring
    · change (actualGaussMatrixZ m hm 0 1 : ℝ) + (actualGaussMatrixZ m hm 1 0 : ℝ) = -1
      norm_num [h01, h10]
    · change (actualGaussMatrixZ m hm 1 0 : ℝ) + (actualGaussMatrixZ m hm 0 1 : ℝ) = -1
      norm_num [h10, h01]
    · change (actualGaussMatrixZ m hm 1 1 : ℝ) + (actualGaussMatrixZ m hm 1 1 : ℝ) =
        -2 * (m : ℝ)
      simp only [h11]
      push_cast
      ring
  change (actualSurfaceOrdinaryMatrix m hm).toQuadraticForm' =
    (writtenOrdinaryMatrix m).toQuadraticForm'
  rw [hmatrix]

/-- The unchanged original independent ordinary-signature sub-contract. -/
theorem ordinaryComputation_contract : Task0304.OrdinaryComputationContract := by
  intro hGauss m hm h2
  change (sigPos (actualSurfaceOrdinaryForm m hm) : ℤ) -
    (sigNeg (actualSurfaceOrdinaryForm m hm) : ℤ) = -2
  simpa only [actualSurfaceOrdinaryForm_eq_written hGauss m hm h2] using
    writtenOrdinaryQuadraticForm_signature m hm

/-- The closed original first component, using the accepted actual four entries. -/
theorem actualSurfaceOrdinarySignature_goal : ActualSurfaceOrdinarySignatureGoal :=
  ordinaryComputation_contract
    KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue.actualGaussFour_goal

end KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature