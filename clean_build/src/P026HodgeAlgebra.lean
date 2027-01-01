import KnotHolonomy.ContractRevision20261020.NativeHodgeArbitraryBasis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inherited actual inverse-Gram formula in positively oriented native
coordinates. Its input is read from an actual alternating tensor below. -/
def inverseGramHodge (G : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → V) : Fin 6 → V :=
  fun k => Real.sqrt G.det • actualTwoFormCoefficientHodge
    (actualTwoFormCoefficientPullback G⁻¹ c) k

/-- Pointwise inverse-Gram covariance follows from the metric pullback and
positive orientation determinant, with no Hodge covariance premise. -/
theorem inverseGramHodge_pullback
    (R G H : Matrix (Fin 4) (Fin 4) ℝ) (hR : 0 < R.det)
    (hG : R.transpose * H * R = G) (c : Fin 6 → V) :
    actualTwoFormCoefficientPullback R (inverseGramHodge H c) =
      inverseGramHodge G (actualTwoFormCoefficientPullback R c) := by
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (ne_of_gt hR)
  have htunit : IsUnit R.transpose.det := by simpa only [Matrix.det_transpose] using hunit
  have hgi : R * G⁻¹ * R.transpose = H⁻¹ := by
    rw [← hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      R * (R⁻¹ * (H⁻¹ * R.transpose⁻¹)) * R.transpose =
          (R * R⁻¹) * H⁻¹ * (R.transpose⁻¹ * R.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = H⁻¹ := by rw [R.mul_nonsing_inv hunit,
        R.transpose.nonsing_inv_mul htunit, Matrix.one_mul, Matrix.mul_one]
  have hvol : Real.sqrt G.det = R.det * Real.sqrt H.det := by
    have hd : G.det = R.det ^ 2 * H.det := by
      rw [← hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hR]
  have ht := actualTwoFormCoefficientPullback_hodge_transpose R
    (actualTwoFormCoefficientPullback (R * G⁻¹) c)
  rw [actualTwoFormCoefficientPullback_comp, hgi] at ht
  unfold inverseGramHodge
  rw [actualTwoFormCoefficientPullback_smul, ht,
    actualTwoFormCoefficientPullback_comp]
  funext k
  rw [hvol, mul_smul]
  exact smul_comm _ _ _

/-- Actual fibre maps commute with this scalar geometric formula. -/
theorem coefficientPullback_map (e : V →L[ℝ] W)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → V) :
    actualTwoFormCoefficientPullback R (fun k => e (c k)) =
      fun k => e (actualTwoFormCoefficientPullback R c k) := by
  funext k
  simp [actualTwoFormCoefficientPullback, map_sum, map_smul]

theorem inverseGramHodge_map (e : V →L[ℝ] W)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → V) :
    inverseGramHodge G (fun k => e (c k)) =
      fun k => e (inverseGramHodge G c k) := by
  unfold inverseGramHodge
  rw [coefficientPullback_map]
  funext k
  simp only [actualTwoFormCoefficientHodge, map_smul]

#print axioms inverseGramHodge_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
