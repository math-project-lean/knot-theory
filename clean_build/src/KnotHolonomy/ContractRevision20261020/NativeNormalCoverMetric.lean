import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverShiftedMetric

/-! Exact pullback of the ORIGINAL four-dimensional coneTensor. The
surface metric and angular connection are the original ones, and both
arguments use the differential of the SAME normal covering map. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetric
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open PositiveWeightSupply NativeNormalCoverMetricCoordinates NativeNormalCoverShiftedMetric

def actualCoverMetricExtension (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) : ℝ :=
  b.tensor (ASDGeometry.baseCoordinates z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
        (ASDGeometry.baseCoordinates u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
        (ASDGeometry.baseCoordinates v)) +
    ⟪ASDGeometry.normalProjection u +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) / (nu : ℝ)) •
          quarterTurn (ASDGeometry.normalProjection z),
      ASDGeometry.normalProjection v +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v) / (nu : ℝ)) •
          quarterTurn (ASDGeometry.normalProjection z)⟫_ℝ

theorem actualConeTensor_split (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.coneTensor nu b a z u v =
      b.tensor (ASDGeometry.baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates v)) +
      (metric (nu : ℝ) (ASDGeometry.normalProjection z)
          (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v) +
        ‖ASDGeometry.normalProjection z‖ ^ 2 / (nu : ℝ) ^ 2 *
          (thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) *
              a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v) +
            a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) *
              thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection v) +
            a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) *
              a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v))) := by
  rw [ASDGeometry.coneTensor, actualRadialCoefficient_normalForm,
    actualRadialCoefficient_normalForm, actualAngularCoefficient_normalForm z u hz,
    actualAngularCoefficient_normalForm z v hz, ← actualNormalProjection_norm]
  rw [metric, coneAngularForm_eq_thetaForm hz]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_pow]
  ring

/-- The complete actual metric pullback, including the normal connection
shear, equals a polynomial expression in the original normal coordinate.
Only the original base metric and connection coefficients still vary. -/
theorem actualConeTensor_cover_pullback (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.coneTensor nu b a (ASDGeometry.normalUniformizingCoordinates nu z)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z u)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z v) =
        actualCoverMetricExtension nu b a z u v := by
  have hcover : ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) ≠ 0 := by
    rw [actualNormalProjection_uniformizing]
    exact coverMap_ne_zero nu hz
  rw [actualNormalUniformizing_fderiv nu z hz, actualConeTensor_split nu b a _ _ _ hcover]
  simp only [actualBaseCoordinates_uniformizing, actualBaseCoordinates_coverDifferential,
    actualNormalProjection_uniformizing, actualNormalProjection_coverDifferential]
  rw [actualCoverMap_shifted_metric nu hnu (ASDGeometry.normalProjection z) hz]
  unfold actualCoverMetricExtension
  congr 1
  exact congrArg
    (fun p : Model 2 => b.tensor p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (ASDGeometry.baseCoordinates u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (ASDGeometry.baseCoordinates v)))
    (actualBaseCoordinates_uniformizing nu z)

#print axioms actualConeTensor_cover_pullback

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetric
