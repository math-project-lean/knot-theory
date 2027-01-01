import P026HodgeAlgebra

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u

/-- A negative determinant contributes exactly one minus sign to the inherited
coordinate-positive inverse-Gram formula under coefficient pullback. -/
theorem inverseGramHodge_pullback_neg
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R G H : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.det < 0)
    (hG : R.transpose * H * R = G) (c : Fin 6 → V) :
    actualTwoFormCoefficientPullback R (inverseGramHodge H c) =
      (-1 : ℝ) • inverseGramHodge G (actualTwoFormCoefficientPullback R c) := by
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (ne_of_lt hR)
  have htunit : IsUnit R.transpose.det := by
    simpa only [Matrix.det_transpose] using hunit
  have hgi : R * G⁻¹ * R.transpose = H⁻¹ := by
    rw [← hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      R * (R⁻¹ * (H⁻¹ * R.transpose⁻¹)) * R.transpose =
          (R * R⁻¹) * H⁻¹ * (R.transpose⁻¹ * R.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = H⁻¹ := by rw [R.mul_nonsing_inv hunit,
        R.transpose.nonsing_inv_mul htunit, Matrix.one_mul, Matrix.mul_one]
  have hvol : Real.sqrt G.det = (-R.det) * Real.sqrt H.det := by
    have hd : G.det = R.det ^ 2 * H.det := by
      rw [← hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_neg hR]
  have hscale : Real.sqrt H.det * R.det =
      (-1 : ℝ) * Real.sqrt G.det := by
    rw [hvol]
    ring
  have ht := actualTwoFormCoefficientPullback_hodge_transpose R
    (actualTwoFormCoefficientPullback (R * G⁻¹) c)
  rw [actualTwoFormCoefficientPullback_comp, hgi] at ht
  unfold inverseGramHodge
  rw [actualTwoFormCoefficientPullback_smul, ht,
    actualTwoFormCoefficientPullback_comp]
  funext k
  let a : V := actualTwoFormCoefficientHodge
    (actualTwoFormCoefficientPullback (R * G⁻¹) c) k
  change Real.sqrt H.det • (R.det • a) = (-1 : ℝ) • (Real.sqrt G.det • a)
  simp only [smul_smul, hscale]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
