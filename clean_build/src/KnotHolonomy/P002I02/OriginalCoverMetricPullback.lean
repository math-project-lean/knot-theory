import KnotHolonomy.P002I02.OriginalOffAxisDensity
import KnotHolonomy.P002I02.OriginalCoverCoefficients

/-! Exact metric readback through the original radius-preserving normal
uniformizer. Its off-axis derivative is the actual derivative of the
original map, never the derivative of a substituted polynomial cover. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem originalBaseCoordinates_uniformizing (nu : ℕ) (z : Model 4) :
    ASDGeometry.baseCoordinates (ASDGeometry.normalUniformizingCoordinates nu z) =
      ASDGeometry.baseCoordinates z := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.baseCoordinates, ASDGeometry.normalUniformizingCoordinates,
      ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
      EuclideanSpace.inner_single_left]

theorem originalNormalUniformizingCoordinates_fderiv (nu : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z =
      ASDGeometry.tangentialProjection + ASDGeometry.normalInclusion.comp
        ((fderiv ℝ (NormalCone.coverMap nu) (ASDGeometry.normalProjection z)).comp
          ASDGeometry.normalProjection) := by
  have hm := (NormalCone.coverMap_contDiffAt nu hz).differentiableAt (by simp)
  exact (ASDGeometry.tangentialProjection.hasFDerivAt.add
    (ASDGeometry.normalInclusion.hasFDerivAt.comp z
      (hm.hasFDerivAt.comp z ASDGeometry.normalProjection.hasFDerivAt))).fderiv

theorem originalBaseCoordinates_uniformizing_fderiv (nu : ℕ) (z u : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.baseCoordinates (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z u) =
      ASDGeometry.baseCoordinates u := by
  rw [originalNormalUniformizingCoordinates_fderiv nu z hz]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.baseCoordinates, ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]

theorem originalNormalProjection_uniformizing_fderiv (nu : ℕ) (z u : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.normalProjection (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z u) =
      fderiv ℝ (NormalCone.coverMap nu) (ASDGeometry.normalProjection z)
        (ASDGeometry.normalProjection u) := by
  rw [originalNormalUniformizingCoordinates_fderiv nu z hz]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]

theorem originalNormalRadius_eq_norm (z : Model 4) :
    ASDGeometry.normalRadius z = ‖ASDGeometry.normalProjection z‖ := by
  rw [ASDGeometry.normalRadius, ← Real.sqrt_sq (norm_nonneg (ASDGeometry.normalProjection z))]
  congr 1
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, ASDGeometry.normalProjection,
    EuclideanSpace.inner_single_left]

theorem originalRadialCoefficient_eq_radialForm (z u : Model 4) :
    ASDGeometry.radialCoefficient z u =
      NormalCone.radialForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  rw [NormalCone.radialForm_apply]
  simp only [NormalCone.radialUnit, real_inner_smul_left]
  rw [NormalCone.inner_coordinates, ← originalNormalRadius_eq_norm]
  simp [ASDGeometry.radialCoefficient, ASDGeometry.normalProjection, div_eq_mul_inv,
    EuclideanSpace.inner_single_left]
  ring

theorem originalThetaForm_cartesian (z u : Model 2) (hz : z ≠ 0) :
    NormalCone.thetaForm z u = (z 0 * u 1 - z 1 * u 0) / (z 0 ^ 2 + z 1 ^ 2) := by
  have hs : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rw [hs, NormalCone.thetaForm_eq hz]
  simp [NormalCone.angularForm_apply, NormalCone.angularUnit,
    NormalCone.inner_coordinates, NormalCone.quarterTurn, real_inner_smul_left,
    div_eq_mul_inv, pow_two]
  ring

theorem originalAngularCoefficient_eq_thetaForm (z u : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.angularCoefficient z u =
      NormalCone.thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  rw [originalThetaForm_cartesian _ _ hz]
  simp [ASDGeometry.angularCoefficient, ASDGeometry.normalProjection,
    EuclideanSpace.inner_single_left]

theorem originalThetaForm_norm_sq (z u : Model 2) (hz : z ≠ 0) :
    ‖z‖ ^ 2 * NormalCone.thetaForm z u = inner ℝ (NormalCone.quarterTurn z) u := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [NormalCone.thetaForm_eq hz]
  simp only [smul_apply, smul_eq_mul, NormalCone.angularForm_apply,
    NormalCone.angularUnit, real_inner_smul_left]
  field_simp

/-- The exact twisted cone normal term pulls back to its smooth completed
square. The two real constants are the original normal-connection readouts
on the base tangent vectors. -/
theorem originalTwistedCone_pullback (nu : ℕ) (hnu : nu ≠ 0)
    (z u v : Model 2) (hz : z ≠ 0) (au av : ℝ) :
    NormalCone.radialForm (NormalCone.coverMap nu z)
        (fderiv ℝ (NormalCone.coverMap nu) z u) *
      NormalCone.radialForm (NormalCone.coverMap nu z)
        (fderiv ℝ (NormalCone.coverMap nu) z v) +
      ‖NormalCone.coverMap nu z‖ ^ 2 / (nu : ℝ) ^ 2 *
        (NormalCone.thetaForm (NormalCone.coverMap nu z)
          (fderiv ℝ (NormalCone.coverMap nu) z u) + au) *
        (NormalCone.thetaForm (NormalCone.coverMap nu z)
          (fderiv ℝ (NormalCone.coverMap nu) z v) + av) =
      inner ℝ (u + (au / (nu : ℝ)) • NormalCone.quarterTurn z)
        (v + (av / (nu : ℝ)) • NormalCone.quarterTurn z) := by
  have hn : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu
  have hm := NormalCone.coverMap_metric_pullback hnu hz u v
  rw [NormalCone.metric,
    NormalCone.coneAngularForm_eq_thetaForm (NormalCone.coverMap_ne_zero nu hz)] at hm
  simp only [smul_apply, smul_eq_mul, NormalCone.coverMap_norm,
    NormalCone.coverMap_thetaForm nu hz] at hm
  rw [NormalCone.coverMap_norm, NormalCone.coverMap_thetaForm nu hz,
    NormalCone.coverMap_thetaForm nu hz]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, NormalCone.quarterTurn_norm]
  rw [← originalThetaForm_norm_sq z v hz,
    real_inner_comm (NormalCone.quarterTurn z) u, ← originalThetaForm_norm_sq z u hz]
  field_simp at hm ⊢
  linear_combination (nu : ℝ) ^ 2 * hm

#print axioms originalBaseCoordinates_uniformizing
#print axioms originalNormalUniformizingCoordinates_fderiv
#print axioms originalBaseCoordinates_uniformizing_fderiv
#print axioms originalNormalProjection_uniformizing_fderiv
#print axioms originalNormalRadius_eq_norm
#print axioms originalRadialCoefficient_eq_radialForm
#print axioms originalThetaForm_cartesian
#print axioms originalAngularCoefficient_eq_thetaForm
#print axioms originalThetaForm_norm_sq
#print axioms originalTwistedCone_pullback

end KnotHolonomy.P002I02
