import KnotHolonomy.P002I02.OriginalCoverMetricReadout
import KnotHolonomy.P002I02.OriginalNormalChartDensity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.P002I02

private def coord (i : Fin 4) : Model 4 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private theorem coord_apply (i : Fin 4) (v : Model 4) : coord i v = v i := rfl

private def baseCLM : Model 4 →L[ℝ] Model 2 :=
  (coord 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (coord 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem baseCLM_apply (v : Model 4) : baseCLM v = ASDGeometry.baseCoordinates v := rfl

private def radialCLM (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (z 2 / ASDGeometry.normalRadius z) • coord 2 + (z 3 / ASDGeometry.normalRadius z) • coord 3

private theorem radialCLM_apply (z v : Model 4) :
    radialCLM z v = ASDGeometry.radialCoefficient z v := by
  simp only [radialCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, coord_apply, ASDGeometry.radialCoefficient, add_div]
  ring

private def angularCLM (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (z 2 / ((z 2)^2 + (z 3)^2)) • coord 3 - (z 3 / ((z 2)^2 + (z 3)^2)) • coord 2

private theorem angularCLM_apply (z v : Model 4) :
    angularCLM z v = ASDGeometry.angularCoefficient z v := by
  simp only [angularCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, coord_apply, ASDGeometry.angularCoefficient, sub_div]
  ring

private def surfaceTangentCLM (z : Model 4) :
    Model 4 →L[ℝ] TangentSpace (𝓡 2) (ASDGeometry.baseCoordinates z) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm.toContinuousLinearMap.comp
    baseCLM

private def baseTensorCLM (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := by
  let T := surfaceTangentCLM z
  let g := b.tensor (ASDGeometry.baseCoordinates z)
  let L : Model 4 →ₗ[ℝ] Model 4 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v w => g (T v) (T w))
    (by intro v v' w; simp [map_add])
    (by intro c v w; simp [map_smul])
    (by intro v w w'; simp [map_add])
    (by intro c v w; simp [map_smul])
  exact LinearMap.toContinuousLinearMap
    { toFun := fun v => (L v).toContinuousLinearMap
      map_add' := by intro v w; ext x; exact congrArg (fun M => M x) (L.map_add v w)
      map_smul' := by intro c v; ext x; exact congrArg (fun M => M x) (L.map_smul c v) }

private theorem baseTensorCLM_apply (b : SmoothMetric (n := 2) (Model 2)) (z v w : Model 4) :
    baseTensorCLM b z v w =
      b.tensor (ASDGeometry.baseCoordinates z) (surfaceTangentCLM z v) (surfaceTangentCLM z w) := rfl

private def coneTensorCLM (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  let r := radialCLM z
  let θa := angularCLM z + (a (ASDGeometry.baseCoordinates z)).comp baseCLM
  baseTensorCLM b z + r.smulRight r +
    ((ASDGeometry.normalRadius z)^2 / (nu : ℝ)^2) • θa.smulRight θa

private theorem coneTensorCLM_apply (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v w : Model 4) :
    coneTensorCLM nu b a z v w = ASDGeometry.coneTensor nu b a z v w := by
  simp only [coneTensorCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    baseTensorCLM_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, surfaceTangentCLM,
    ContinuousLinearEquiv.coe_coe, baseCLM_apply, radialCLM_apply, angularCLM_apply,
    ASDGeometry.coneTensor]
  ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The Cartesian Gram density of the same smooth, four-dimensional original full-cover metric. -/
def originalFullCoverGramDensity (p : Completion.Surface d) (z : Model 4) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin 4 =>
    originalFullCoverMetric S p z (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (EuclideanSpace.basisFun (Fin 4) ℝ j)))

theorem originalFullCoverGramDensity_continuous (hS : S.GeometryConditions)
    (p : Completion.Surface d) : Continuous (originalFullCoverGramDensity S p) := by
  have hg : Continuous (fun z : Model 4 => (fun i j : Fin 4 =>
      originalFullCoverMetric S p z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (((originalFullCoverMetric_smooth S hS p).continuous).clm_apply
      continuous_const).clm_apply continuous_const
  exact Real.continuous_sqrt.comp hg.matrix_det

/-- Off the exact original normal axis, the full cover Gram density is the original chart
density times the absolute Jacobian of the original radius-preserving uniformizer. -/
theorem originalFullCoverGramDensity_densityJacobian (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    originalFullCoverGramDensity S p z =
      |(fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).det| *
        originalConeDensityExtension nu (S.metricData.surfaceMetrics p)
          (ASDGeometry.normalUniformizingCoordinates nu z) := by
  let y := ASDGeometry.normalUniformizingCoordinates nu z
  let L := fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z
  let b := S.metricData.surfaceMetrics p
  let a := S.metricData.normalConnections p
  let g := coneTensorCLM nu b a y
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hyd : ASDGeometry.normalProjection y ≠ 0 := by
    change ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) ≠ 0
    rw [originalNormalUniformizingCoordinates_normalProjection]
    exact NormalCone.coverMap_ne_zero nu hz
  have hy : ¬ (y 2 = 0 ∧ y 3 = 0) := by
    rintro ⟨h₂, h₃⟩
    apply hyd
    simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left, h₂, h₃]
  have hpull : (fun i j : Fin 4 => originalFullCoverMetric S p z (e i) (e j)) =
      (fun i j : Fin 4 => g (L (e i)) (L (e j))) := by
    funext i j
    simp only [g, coneTensorCLM_apply, originalFullCoverMetric, originalCoverMetricBilinear_apply]
    exact (originalConeTensor_uniformizing_pullback nu (Nat.ne_of_gt hS.metric.1)
      b a z (e i) (e j) hz).symm
  have hgram : (fun i j : Fin 4 => g (e i) (e j)) = originalConeCartesianGram nu b a y := by
    funext i j
    exact coneTensorCLM_apply nu b a y (e i) (e j)
  change Real.sqrt (Matrix.det (fun i j : Fin 4 =>
    originalFullCoverMetric S p z (e i) (e j))) =
      |L.det| * originalConeDensityExtension nu b y
  rw [hpull, cartesianGram_pullback_density g L, hgram,
    originalConeDensity_eq_extension nu (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.metric.1)) b a y hy]

end KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity
