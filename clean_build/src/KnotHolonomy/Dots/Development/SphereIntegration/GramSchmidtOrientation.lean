import KnotHolonomy.Dots.Development.SphereIntegration.GramSchmidtThreeBasis

/-! Positive determinant of the existing explicit Gram-Schmidt coefficient frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration

def gsThreeNormalizedRows (B : LinearMap.BilinForm ℝ R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => gsThreeNormalized B i j

theorem gsThreeNormalizedRows_det (B : LinearMap.BilinForm ℝ R3) :
    (gsThreeNormalizedRows B).det =
      (gsThreeLength B 0)⁻¹ * (gsThreeLength B 1)⁻¹ * (gsThreeLength B 2)⁻¹ := by
  simp [gsThreeNormalizedRows, Matrix.det_fin_three, gsThreeNormalized, gsThreeRaw,
    gsThreeFirst_zero, gsThreeFirst_one, gsThreeFirst_two,
    gsThreeSecond_one, gsThreeSecond_two, gsThreeThird_two]

theorem gsThreeNormalizedRows_det_pos (B : LinearMap.BilinForm ℝ R3)
    (hB : B.toQuadraticMap.PosDef) : 0 < (gsThreeNormalizedRows B).det := by
  rw [gsThreeNormalizedRows_det]
  exact mul_pos (mul_pos (inv_pos.mpr (gsThreeLength_pos B hB 0))
    (inv_pos.mpr (gsThreeLength_pos B hB 1))) (inv_pos.mpr (gsThreeLength_pos B hB 2))

end KnotHolonomy.Dots.Development.SphereIntegration
