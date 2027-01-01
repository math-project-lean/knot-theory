import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover

/-! The actual normal cover with the SAME angular connection term. Its
pulled-back pairing is the Euclidean pairing after the explicit linear
shear by a quarter-turn of the original normal vector. This identity is
the reason the full four-dimensional cone metric extends smoothly on the
uniformizing source, even though its base cover is not smooth at zero. -/
noncomputable section
open scoped InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverShiftedMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- Exact pullback, with both connection components evaluated on the
same pair of tangents. No angular term is dropped from the metric. -/
theorem actualCoverMap_shifted_metric (nu : ℕ) (hnu : 0 < nu)
    (z : E2) (hz : z ≠ 0) (u v : E2) (Au Av : ℝ) :
    metric (nu : ℝ) (coverMap nu z)
        (fderiv ℝ (coverMap nu) z u) (fderiv ℝ (coverMap nu) z v) +
      ‖coverMap nu z‖ ^ 2 / (nu : ℝ) ^ 2 *
        (thetaForm (coverMap nu z) (fderiv ℝ (coverMap nu) z u) * Av +
          Au * thetaForm (coverMap nu z) (fderiv ℝ (coverMap nu) z v) + Au * Av) =
      ⟪u + (Au / (nu : ℝ)) • quarterTurn z,
        v + (Av / (nu : ℝ)) • quarterTurn z⟫_ℝ := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [coverMap_metric_pullback (Nat.ne_of_gt hnu) hz, coverMap_norm,
    coverMap_thetaForm nu hz, coverMap_thetaForm nu hz, thetaForm_eq hz]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, angularForm_apply,
    angularUnit, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, quarterTurn_inner, real_inner_self_eq_norm_sq, quarterTurn_norm]
  rw [real_inner_comm u (quarterTurn z)]
  field_simp [hn, hr]
  <;> ring

#print axioms actualCoverMap_shifted_metric

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverShiftedMetric
