import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupBaseAreaForm
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupAngularDifferential

/-! # Actual base-area pullbacks in the retained local blow-up charts -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localBlowupTwoFormChart (α : LocalBlowupTwoForm) (φ : (ℂ × ℂ) → LocalBlowup)
    (v : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (φ v)).compContinuousLinearMap (localBlowupChartTangent φ v)

theorem localBlowupSphere_chart_derivative
    (φ : (ℂ × ℂ) → LocalBlowup) (ψ : ℂ → BlowupSphere) (v h : ℂ × ℂ)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v)
    (hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ v.1)
    (he : localBlowupSphere ∘ φ = ψ ∘ Prod.fst) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) localBlowupSphere (φ v)) (localBlowupChartTangent φ v h) =
      sphereChartTangent ψ v.1 h.1 := by
  have hc := mfderiv_comp v ((localBlowupSphere_smooth (φ v)).mdifferentiableAt (by simp)) hφ
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ × ℂ => w.1) v :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp v hψ hf
  rw [he, hd] at hc
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm h)) hc
  rw [mfderiv_eq_fderiv, (hasFDerivAt_fst (𝕜 := ℝ)).fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv
  exact hv.symm

theorem localBlowupBaseAreaChart_north (v : ℂ × ℂ) :
    localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom v =
      (exceptionalSphereAreaChart northSphere v.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [localBlowupTwoFormChart, localBlowupBaseAreaForm, exceptionalSphereAreaChart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change exceptionalSphereAreaForm (northSphere v.1)
    (fun i => (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) localBlowupSphere (northBlowupFrom v))
      (localBlowupChartTangent northBlowupFrom v (t i))) = _
  congr 1
  funext i
  exact localBlowupSphere_chart_derivative northBlowupFrom northSphere v (t i)
    ((northBlowupFrom_smooth v).mdifferentiableAt (by simp))
    ((northSphere_smooth v.1).mdifferentiableAt (by simp)) rfl

theorem localBlowupBaseAreaChart_south (v : ℂ × ℂ) :
    localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom v =
      (exceptionalSphereAreaChart southSphere v.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [localBlowupTwoFormChart, localBlowupBaseAreaForm, exceptionalSphereAreaChart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change exceptionalSphereAreaForm (southSphere v.1)
    (fun i => (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) localBlowupSphere (southBlowupFrom v))
      (localBlowupChartTangent southBlowupFrom v (t i))) = _
  congr 1
  funext i
  exact localBlowupSphere_chart_derivative southBlowupFrom southSphere v (t i)
    ((southBlowupFrom_smooth v).mdifferentiableAt (by simp))
    ((southSphere_smooth v.1).mdifferentiableAt (by simp)) rfl

theorem localBlowupBaseAreaChart_north_smooth :
    ContDiff ℝ ∞ (localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom) := by
  have he : localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom =
      fun v : ℂ × ℂ => blowupNormalizedPlanarDensity v.1 •
        exceptionalComplexArea.compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
    funext v
    rw [localBlowupBaseAreaChart_north, exceptionalSphereAreaChart_north]
    rfl
  rw [he]
  exact (exceptionalAreaDensity_smooth.comp contDiff_fst).smul contDiff_const

theorem localBlowupBaseAreaChart_south_smooth :
    ContDiff ℝ ∞ (localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom) := by
  have he : localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom =
      localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom := by
    funext v
    rw [localBlowupBaseAreaChart_north, localBlowupBaseAreaChart_south,
      exceptionalSphereAreaChart_north, exceptionalSphereAreaChart_south]
  rw [he]
  exact localBlowupBaseAreaChart_north_smooth

end KnotHolonomy.Dots.Development.ImmersedCobordism
