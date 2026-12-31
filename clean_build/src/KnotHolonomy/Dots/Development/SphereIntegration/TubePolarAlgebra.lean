import KnotHolonomy.Dots.Development.SphereIntegration.TubeJacobianCorrection

/-! Exact two-dimensional source-frame change for the actual ambient
determinant. The source orientation and determinant multiplier are explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

theorem normalLinearMap_expand (L : E2 →L[ℝ] E4) (u : E2) :
    L u = u 0 • L (EuclideanSpace.single 0 1) + u 1 • L (EuclideanSpace.single 1 1) := by
  have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu, map_add, map_smul, map_smul]

/-- Changing the two normal source directions contributes their exact ordered
real two-frame determinant. -/
theorem tubeAmbientRows_normal_change (T W : E4) (L : E2 →L[ℝ] E4) (u v : E2) :
    (tubeAmbientRows ![T, W, L u, L v]).det = (u 0 * v 1 - u 1 * v 0) *
      (tubeAmbientRows ![T, W, L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)]).det := by
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, u 0, u 1], ![0, 0, v 0, v 1]]
  have hC : C.det = u 0 * v 1 - u 1 * v 0 := by
    rw [Matrix.det_succ_row _ (0 : Fin 4)]
    simp [C, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hf : tubeAmbientRows ![T, W, L u, L v] =
      C * tubeAmbientRows ![T, W, L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)] := by
    ext i j
    fin_cases i <;> simp [C, tubeAmbientRows, Matrix.mul_apply, Fin.sum_univ_succ,
      normalLinearMap_expand L u, normalLinearMap_expand L v]
  rw [hf, Matrix.det_mul, hC]

end KnotHolonomy.Dots.Development.SphereIntegration
