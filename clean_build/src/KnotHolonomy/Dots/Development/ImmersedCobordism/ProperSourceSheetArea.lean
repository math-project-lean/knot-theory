import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceArea

/-! # Literal actual proper-source area pullbacks in the unchanged sheet charts -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def properSourceChartTangent (d : ImmersedDisk K) (φ : ℂ → PuncturedSource d) (u : ℂ) :
    ℂ →L[ℝ] TangentSpace (𝓡∂ 2) (φ u) :=
  (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ u).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap

def properSourceTwoFormChart (d : ImmersedDisk K) (α : ProperSourceTwoForm d)
    (φ : ℂ → PuncturedSource d) (u : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (φ u)).compContinuousLinearMap (properSourceChartTangent d φ u)

theorem properSourceInclusion_chart_derivative (d : ImmersedDisk K) (φ : ℂ → PuncturedSource d) (u h : ℂ)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) φ u) :
    properSourceInclusionDifferential d (φ u) (properSourceChartTangent d φ u h) =
      fderiv ℝ (fun w => (φ w : E2)) u h := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) u
  have hf := ((puncturedSource_inclusion_smooth d) (φ u)).mdifferentiableAt (by simp)
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp u hf hφ)
  rw [mvfderiv_eq_fderiv] at hc
  change (fderiv ℝ (fun w => (φ w : E2)) u) (e (e.symm h)) =
    properSourceInclusionDifferential d (φ u) (properSourceChartTangent d φ u h) at hc
  rw [ContinuousLinearEquiv.apply_symm_apply] at hc
  exact hc.symm

theorem sourceSheetComplexChart_inverse_fderiv (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    fderiv ℝ (fun v => ((sourceSheetComplexChart d y b).symm v : E2)) u =
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [(sourceSheetComplexChart_inverse_value_eventuallyEq d y b hu).fderiv_eq]
  exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.const_add _).fderiv

theorem physicalSourceArea_repr (v : Fin 2 → ℂ) :
    physicalSourceArea (Complex.orthonormalBasisOneI.repr ∘ v) = exceptionalComplexArea v := by
  rw [physicalSourceArea, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply (v i)

/-- Both original source sheet charts have the actual positive complex area, without conjugation. -/
theorem properSourceReferenceArea_sheet (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    properSourceTwoFormChart d (properSourceReferenceArea d) (sourceSheetComplexChart d y b).symm u =
      exceptionalComplexArea := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [properSourceTwoFormChart, properSourceReferenceArea, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : properSourceInclusionDifferential d ((sourceSheetComplexChart d y b).symm u) ∘
      properSourceChartTangent d (sourceSheetComplexChart d y b).symm u ∘ t =
      Complex.orthonormalBasisOneI.repr ∘ t := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, properSourceInclusion_chart_derivative d _ u (t i)
      ((sourceSheetComplexChart_inverse_smoothAt d y b hu).mdifferentiableAt (by simp)),
      sourceSheetComplexChart_inverse_fderiv d y b u hu]
    rfl
  rw [he, physicalSourceArea_repr]

end KnotHolonomy.Dots.Development.ImmersedCobordism
