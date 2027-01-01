import KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
import KnotHolonomy.ContractRevision20261020.PositiveWeightConeRadialAlgebra

/-! Literal coordinate and differential identities for the unchanged
four-dimensional normal cover. Every projection below is identified with
the projection in the original coneTensor before it is used. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open PositiveWeightSupply NativeNormalCoverSections

def actualBaseProjection : Model 4 →L[ℝ] Model 2 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem actualBaseProjection_apply (z : Model 4) :
    actualBaseProjection z = ASDGeometry.baseCoordinates z := by
  ext i
  fin_cases i <;>
    simp [actualBaseProjection, ASDGeometry.baseCoordinates, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem actualBaseProjection_tangentialProjection (z : Model 4) :
    actualBaseProjection (ASDGeometry.tangentialProjection z) = actualBaseProjection z := by
  ext i
  fin_cases i <;>
    simp [actualBaseProjection, ASDGeometry.tangentialProjection, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem actualBaseProjection_normalInclusion (v : Model 2) :
    actualBaseProjection (ASDGeometry.normalInclusion v) = 0 := by
  ext i
  fin_cases i <;>
    simp [actualBaseProjection, ASDGeometry.normalInclusion, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem actualNormalProjection_coordinates (z : Model 4) :
    ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem actualNormalProjection_norm_sq (z : Model 4) :
    ‖ASDGeometry.normalProjection z‖ ^ 2 = (z 2)^2 + (z 3)^2 := by
  simp [actualNormalProjection_coordinates, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]

theorem actualNormalProjection_norm (z : Model 4) :
    ‖ASDGeometry.normalProjection z‖ = ASDGeometry.normalRadius z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [actualNormalProjection_norm_sq]
  exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm

theorem actualRadialCoefficient_normalForm (z u : Model 4) :
    ASDGeometry.radialCoefficient z u =
      radialForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  rw [ASDGeometry.radialCoefficient, ← actualNormalProjection_norm, radialForm_apply]
  simp [radialUnit, inner_smul_left, inner_coordinates,
    actualNormalProjection_coordinates, div_eq_mul_inv]
  ring

theorem actualAngularCoefficient_normalForm (z u : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.angularCoefficient z u =
      thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  have hn : ‖ASDGeometry.normalProjection z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have ht : thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) =
      (z 2 * u 3 - z 3 * u 2) / ‖ASDGeometry.normalProjection z‖ ^ 2 := by
    rw [thetaForm_eq hz]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, angularForm_apply,
      angularUnit, inner_smul_left, RCLike.conj_to_real]
    rw [inner_coordinates]
    simp only [quarterTurn_apply, actualNormalProjection_coordinates,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    field_simp [hn]
    <;> ring
  rw [ht, actualNormalProjection_norm_sq]
  rfl

theorem actualBaseCoordinates_uniformizing (nu : ℕ) (z : Model 4) :
    ASDGeometry.baseCoordinates (ASDGeometry.normalUniformizingCoordinates nu z) =
      ASDGeometry.baseCoordinates z := by
  simp only [← actualBaseProjection_apply, ASDGeometry.normalUniformizingCoordinates,
    map_add, actualBaseProjection_tangentialProjection,
    actualBaseProjection_normalInclusion, add_zero]

def actualNormalUniformizingDifferential (nu : ℕ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 :=
  ASDGeometry.tangentialProjection + ASDGeometry.normalInclusion.comp
    ((fderiv ℝ (coverMap nu) (ASDGeometry.normalProjection z)).comp
      ASDGeometry.normalProjection)

theorem actualNormalUniformizing_hasFDerivAt (nu : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    HasFDerivAt (ASDGeometry.normalUniformizingCoordinates nu)
      (actualNormalUniformizingDifferential nu z) z := by
  exact ASDGeometry.tangentialProjection.hasFDerivAt.add
    (ASDGeometry.normalInclusion.hasFDerivAt.comp z
      (((coverMap_contDiffAt nu hz).differentiableAt (by simp)).hasFDerivAt.comp z
        ASDGeometry.normalProjection.hasFDerivAt))

theorem actualNormalUniformizing_fderiv (nu : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z =
      actualNormalUniformizingDifferential nu z :=
  (actualNormalUniformizing_hasFDerivAt nu z hz).fderiv

theorem actualBaseCoordinates_coverDifferential (nu : ℕ) (z u : Model 4) :
    ASDGeometry.baseCoordinates (actualNormalUniformizingDifferential nu z u) =
      ASDGeometry.baseCoordinates u := by
  simp only [← actualBaseProjection_apply, actualNormalUniformizingDifferential,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_add,
    actualBaseProjection_tangentialProjection, actualBaseProjection_normalInclusion, add_zero]

theorem actualNormalProjection_coverDifferential (nu : ℕ) (z u : Model 4) :
    ASDGeometry.normalProjection (actualNormalUniformizingDifferential nu z u) =
      fderiv ℝ (coverMap nu) (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  simp only [actualNormalUniformizingDifferential, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, map_add,
    actualNormalProjection_tangentialProjection, actualNormalProjection_normalInclusion, zero_add]

#print axioms actualAngularCoefficient_normalForm
#print axioms actualNormalUniformizing_fderiv

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
