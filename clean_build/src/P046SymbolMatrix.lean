import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open scoped BigOperators Matrix

namespace P046.SymbolMatrix

/-- The original scalar-minus, normalized positive-SD coefficient matrix.
The positive-SD coordinates are 01+23, 02+31, 03+12. The two square-root
factors in the actual half-SD normalization cancel its projection factor. -/
def asd (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

def covectorSquare (ξ : Fin 4 → ℝ) : ℝ := ∑ j, ξ j ^ 2

theorem asd_gram (ξ : Fin 4 → ℝ) :
    (asd ξ).transpose * asd ξ = covectorSquare ξ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [asd, covectorSquare, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem asd_cogram (ξ : Fin 4 → ℝ) :
    asd ξ * (asd ξ).transpose = covectorSquare ξ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [asd, covectorSquare, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem covectorSquare_nonneg (ξ : Fin 4 → ℝ) : 0 ≤ covectorSquare ξ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem covectorSquare_eq_zero_iff (ξ : Fin 4 → ℝ) :
    covectorSquare ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    have hh : ∀ j ∈ (Finset.univ : Finset (Fin 4)), ξ j ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
    funext j
    exact eq_zero_of_pow_eq_zero (hh j (Finset.mem_univ j))
  · rintro rfl
    simp [covectorSquare]

theorem covectorSquare_pos (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < covectorSquare ξ :=
  lt_of_le_of_ne (covectorSquare_nonneg ξ)
    (Ne.symm ((covectorSquare_eq_zero_iff ξ).not.mpr hξ))

def asdInverse (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (covectorSquare ξ)⁻¹ • (asd ξ).transpose

theorem asdInverse_mul (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    asdInverse ξ * asd ξ = 1 := by
  rw [asdInverse, Matrix.smul_mul, asd_gram, smul_smul,
    inv_mul_cancel₀ (covectorSquare_pos ξ hξ).ne', one_smul]

theorem mul_asdInverse (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    asd ξ * asdInverse ξ = 1 := by
  rw [asdInverse, Matrix.mul_smul, asd_cogram, smul_smul,
    inv_mul_cancel₀ (covectorSquare_pos ξ hξ).ne', one_smul]

/-- Differential formal-adjoint leading symbol, before the Fourier 2πi. -/
def adjointCoefficient (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(asd ξ).transpose

def adjointCoefficientInverse (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(covectorSquare ξ)⁻¹ • asd ξ

theorem adjointCoefficient_mul_inverse (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    adjointCoefficient ξ * adjointCoefficientInverse ξ = 1 := by
  unfold adjointCoefficient adjointCoefficientInverse
  rw [Matrix.mul_smul, Matrix.neg_mul, asd_gram, smul_neg, smul_smul]
  rw [neg_mul, neg_smul, neg_neg,
    inv_mul_cancel₀ (covectorSquare_pos ξ hξ).ne', one_smul]

theorem adjointCoefficient_inverse_mul (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    adjointCoefficientInverse ξ * adjointCoefficient ξ = 1 := by
  unfold adjointCoefficient adjointCoefficientInverse
  rw [Matrix.smul_mul, Matrix.mul_neg, asd_cogram, smul_neg, smul_smul]
  rw [neg_mul, neg_smul, neg_neg,
    inv_mul_cancel₀ (covectorSquare_pos ξ hξ).ne', one_smul]

end P046.SymbolMatrix
