import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverJacobian

/-! The exact four-dimensional Jacobian of the original normal cover.
The two tangential coordinates are unchanged and the actual normal
Jacobian is the already derived integer degree. -/
noncomputable section
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeFourDimensionalNormalJacobian
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeNormalCoverMetricCoordinates NativeNormalCoverJacobian

def actualNormalBlock (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1,0,0,0], ![0,1,0,0], ![0,0,A 0 0,A 0 1], ![0,0,A 1 0,A 1 1]]

theorem actualNormalBlock_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (actualNormalBlock A).det = A.det := by
  rw [Matrix.det_succ_row_zero]
  simp [actualNormalBlock, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.det_fin_two]

def actualNormalDerivativeMatrix (nu : ℕ) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).toLinearMap

theorem actualNormalDerivativeMatrix_block (nu : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    actualNormalDerivativeMatrix nu z =
      actualNormalBlock (actualCoverDerivativeMatrix nu (ASDGeometry.normalProjection z)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNormalDerivativeMatrix, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, actualNormalUniformizing_fderiv nu z hz,
      actualNormalUniformizingDifferential, ASDGeometry.normalProjection,
      ASDGeometry.normalInclusion, ASDGeometry.tangentialProjection,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ, actualNormalBlock, actualCoverDerivativeMatrix_apply]

/-- Exact absolute determinant in the original ordered four coordinates. -/
theorem actualNormalUniformizing_abs_det_fderiv (nu : ℕ) (hnu : 0 < nu)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    |(fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).det| = (nu : ℝ) := by
  have he : (actualNormalDerivativeMatrix nu z).det =
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).toLinearMap
  rw [← he, actualNormalDerivativeMatrix_block nu z hz, actualNormalBlock_det]
  have hn : (actualCoverDerivativeMatrix nu (ASDGeometry.normalProjection z)).det =
      (fderiv ℝ
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu)
        (ASDGeometry.normalProjection z)).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _
  rw [hn]
  exact actualCoverMap_abs_det_fderiv nu hnu _ hz

/-- Actual change of variables on any injective off-axis four-dimensional
sheet, for every nonnegative integrand. -/
theorem actualNormalUniformizing_lintegral_image (nu : ℕ) (hnu : 0 < nu)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hoff : ∀ z ∈ S, ASDGeometry.normalProjection z ≠ 0)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) S)
    (f : Model 4 → ℝ≥0∞) :
    ∫⁻ y in ASDGeometry.normalUniformizingCoordinates nu '' S, f y =
      ∫⁻ z in S, (nu : ℝ≥0∞) * f (ASDGeometry.normalUniformizingCoordinates nu z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z hz => (actualNormalUniformizing_hasFDerivAt nu z (hoff z hz)).hasFDerivWithinAt)
    hinj f]
  apply setLIntegral_congr_fun hS
  intro z hz
  change ENNReal.ofReal |(actualNormalUniformizingDifferential nu z).det| *
      f (ASDGeometry.normalUniformizingCoordinates nu z) = _
  rw [← actualNormalUniformizing_fderiv nu z (hoff z hz),
    actualNormalUniformizing_abs_det_fderiv nu hnu z (hoff z hz), ENNReal.ofReal_natCast]

#print axioms actualNormalUniformizing_abs_det_fderiv
#print axioms actualNormalUniformizing_lintegral_image

end KnotHolonomy.ContractRevision20261020.NativeFourDimensionalNormalJacobian
