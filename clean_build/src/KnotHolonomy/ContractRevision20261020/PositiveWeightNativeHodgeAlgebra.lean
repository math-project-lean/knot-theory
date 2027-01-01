import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Finite coefficient identities for the ORIGINAL ordered pairs 01,02,03,23,31,12.
These identities will be applied to the actual tensor coefficients and the
actual inverse metric square root, to prove the original Hodge norm estimate.
The determinant factor and the original complementary-pair signs are retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pullback of actual alternating two-form coefficients by a four-frame
matrix, using exactly the original pair order and its oriented 2x2 minors. -/
def actualTwoFormCoefficientPullback (R : Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin 6 → W) (k : Fin 6) : W :=
  ∑ l : Fin 6,
    (R (ASDGeometry.pairFirst l) (ASDGeometry.pairFirst k) *
        R (ASDGeometry.pairSecond l) (ASDGeometry.pairSecond k) -
      R (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond k) *
        R (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst k)) • c l

def actualTwoFormCoefficientHodge (c : Fin 6 → W) (k : Fin 6) : W :=
  c (ASDGeometry.complementaryPair k)

theorem actualTwoFormCoefficientHodge_twice (c : Fin 6 → W) :
    actualTwoFormCoefficientHodge (actualTwoFormCoefficientHodge c) = c := by
  funext k
  fin_cases k <;> rfl

theorem actualTwoFormCoefficientPullback_smul
    (R : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) (c : Fin 6 → W) :
    actualTwoFormCoefficientPullback R (fun k => r • c k) =
      fun k => r • actualTwoFormCoefficientPullback R c k := by
  funext k
  simp only [actualTwoFormCoefficientPullback, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [mul_comm r]

/-- Composition uses the actual frame-matrix order: pullback by S after R
corresponds to the matrix product R*S. -/
theorem actualTwoFormCoefficientPullback_comp
    (R S : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → W) :
    actualTwoFormCoefficientPullback S (actualTwoFormCoefficientPullback R c) =
      actualTwoFormCoefficientPullback (R * S) c := by
  funext k
  fin_cases k <;>
    simp [actualTwoFormCoefficientPullback, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> module

/-- The determinant identity underlying Hodge change of frame.  It holds
without assuming invertibility and therefore has no hidden inverse premise. -/
theorem actualTwoFormCoefficientPullback_hodge_transpose
    (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → W) :
    actualTwoFormCoefficientPullback R
      (actualTwoFormCoefficientHodge (actualTwoFormCoefficientPullback Rᵀ c)) =
        fun k => R.det • actualTwoFormCoefficientHodge c k := by
  funext k
  rw [Matrix.det_succ_row_zero]
  fin_cases k <;>
    simp [actualTwoFormCoefficientPullback, actualTwoFormCoefficientHodge,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair,
      Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.sum_univ_succ, Fin.succAbove] <;> module

/-- Substituting the actual inverse-square-root factorization gives the
coefficient identity used by the original inverse-Gram Hodge formula. -/
theorem actualTwoFormCoefficientPullback_hodge_inverseGram
    (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → W) :
    actualTwoFormCoefficientPullback R
      (actualTwoFormCoefficientHodge (actualTwoFormCoefficientPullback (R * Rᵀ) c)) =
        fun k => R.det •
          actualTwoFormCoefficientHodge (actualTwoFormCoefficientPullback R c) k := by
  rw [← actualTwoFormCoefficientPullback_comp R Rᵀ c,
    actualTwoFormCoefficientPullback_hodge_transpose]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
