import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceFormRatio

/-! # Actual old half-space area coefficients including both proper-source boundaries -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def properSourceAmbientChartAt (d : ImmersedDisk K) (p : PuncturedSource d) : AmbientHalfspaceChart (PuncturedSource d) :=
  annulusCharts (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball p

theorem properSourceAmbientChartAt_chart (d : ImmersedDisk K) (p : PuncturedSource d) :
    (properSourceAmbientChartAt d p).chart p = chartAt (EuclideanHalfSpace 2) p := rfl

def properSourceExtendedTangent (d : ImmersedDisk K) (p : PuncturedSource d) (v : E2) :
    E2 →L[ℝ] TangentSpace (𝓡∂ 2) ((extChartAt (𝓡∂ 2) p).symm v) :=
  (mfderivWithin 𝓘(ℝ, E2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) p).symm (range (𝓡∂ 2)) v).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.toContinuousLinearMap

def properSourceTwoFormExtended (d : ImmersedDisk K) (α : ProperSourceTwoForm d) (p : PuncturedSource d) (v : E2) :
    E2 [⋀^Fin 2]→L[ℝ] ℝ :=
  (α ((extChartAt (𝓡∂ 2) p).symm v)).compContinuousLinearMap (properSourceExtendedTangent d p v)

theorem properSourceInclusion_extended_value (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : E2) (hv : v ∈ (extChartAt (𝓡∂ 2) p).target) :
    ((extChartAt (𝓡∂ 2) p).symm v : E2) = (properSourceAmbientChartAt d p).ambient.symm v :=
  coordinateInclusion_eq (properSourceAmbientChartAt d p) p hv

theorem properSourceExtended_target_ambient (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : E2) (hv : v ∈ (extChartAt (𝓡∂ 2) p).target) :
    v ∈ (properSourceAmbientChartAt d p).ambient.target := by
  have hv' : (𝓡∂ 2).symm v ∈ (chartAt (EuclideanHalfSpace 2) p).target ∧ v ∈ range (𝓡∂ 2) := by
    change v ∈ ((chartAt (EuclideanHalfSpace 2) p).extend (𝓡∂ 2)).target at hv
    rwa [OpenPartialHomeomorph.extend_target] at hv
  have h : ((𝓡∂ 2).symm v).val ∈ (properSourceAmbientChartAt d p).ambient.target := hv'.1
  rwa [show ((𝓡∂ 2).symm v).val = v from (𝓡∂ 2).right_inv hv'.2] at h

theorem properSourceInclusion_extended_derivative (d : ImmersedDisk K) (p : PuncturedSource d)
    (v h : E2) (hv : v ∈ (extChartAt (𝓡∂ 2) p).target) :
    properSourceInclusionDifferential d ((extChartAt (𝓡∂ 2) p).symm v) (properSourceExtendedTangent d p v h) =
      fderiv ℝ (properSourceAmbientChartAt d p).ambient.symm v h := by
  have hφ := mdifferentiableWithinAt_extend_symm (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := 1) p) hv
  have hu := (𝓡∂ 2).uniqueMDiffOn v ((chartAt (EuclideanHalfSpace 2) p).extend_target_subset_range hv)
  have hf := (puncturedSource_inclusion_smooth d ((extChartAt (𝓡∂ 2) p).symm v)).mdifferentiableAt (by simp)
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp_mfderivWithin v hf hφ hu)
  rw [mvfderivWithin_eq_fderivWithin] at hc
  change fderivWithin ℝ (coordinateInclusion (properSourceAmbientChartAt d p) p) (range (𝓡∂ 2)) v
    (e (e.symm h)) = properSourceInclusionDifferential d ((extChartAt (𝓡∂ 2) p).symm v)
      (properSourceExtendedTangent d p v h) at hc
  rw [ContinuousLinearEquiv.apply_symm_apply, coordinateInclusion_fderivWithin (properSourceAmbientChartAt d p) p hv] at hc
  exact hc.symm

/-- The actual boundary within-differential gives exactly the old ambient inverse-chart area determinant. -/
theorem properSourceReferenceArea_extended (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : E2) (hv : v ∈ (extChartAt (𝓡∂ 2) p).target) :
    properSourceTwoFormExtended d (properSourceReferenceArea d) p v =
      orientationDensity (properSourceAmbientChartAt d p) v • physicalSourceArea := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [properSourceTwoFormExtended, properSourceReferenceArea, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : properSourceInclusionDifferential d ((extChartAt (𝓡∂ 2) p).symm v) ∘
      properSourceExtendedTangent d p v ∘ t =
      (fderiv ℝ (properSourceAmbientChartAt d p).ambient.symm v) ∘ t := by
    funext i
    exact properSourceInclusion_extended_derivative d p v (t i) hv
  rw [he, physicalSourceArea_map]
  rfl

theorem properSourceReferenceArea_orientation (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : E2) (hv : v ∈ (extChartAt (𝓡∂ 2) p).target) :
    0 < orientationDensity (properSourceAmbientChartAt d p) v *
      properSourceTwoFormExtended d (properSourceReferenceArea d) p v (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
  rw [properSourceReferenceArea_extended d p v hv, ContinuousAlternatingMap.smul_apply,
    physicalSourceArea_basis, smul_eq_mul, mul_one]
  exact mul_self_pos.mpr (orientationDensity_ne_zero _ (properSourceExtended_target_ambient d p v hv))

end KnotHolonomy.Dots.Development.ImmersedCobordism
