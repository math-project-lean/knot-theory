import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactTwoForm
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupBaseAreaChart

/-! # Genuine chart formulas for the compact two-form -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem localBlowupScalar_chart_derivative (f : LocalBlowup → ℝ)
    (φ : (ℂ × ℂ) → LocalBlowup) (v h : ℂ × ℂ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (φ v))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) f (φ v) (localBlowupChartTangent φ v h) = fderiv ℝ (f ∘ φ) v h := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp v hf hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (f ∘ φ) v) (e.toContinuousLinearMap (e.symm h)) =
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) f (φ v))
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) (e.symm h)) at hc
  rw [hid] at hc
  exact hc.symm

theorem localBlowupCompactTwoForm_chart (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) :
    localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v =
      realCovectorWedge (fderiv ℝ (localBlowupCutoff b ∘ φ) v) (localBlowupAngularChart φ v) +
        localBlowupCutoff b (φ v) • localBlowupTwoFormChart localBlowupBaseAreaForm φ v := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [localBlowupTwoFormChart, localBlowupCompactTwoForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, realCovectorWedge_apply, Function.comp_apply,
    localBlowupCutoffDifferential]
  rw [localBlowupScalar_chart_derivative _ _ _ _
    ((localBlowupCutoff_smooth b (φ v)).mdifferentiableAt (by simp)) hφ,
    localBlowupScalar_chart_derivative _ _ _ _
    ((localBlowupCutoff_smooth b (φ v)).mdifferentiableAt (by simp)) hφ]
  rfl

theorem localBlowupCompactTwoForm_north_chart (b : ℝ) (v : ℂ × ℂ) :
    localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom v =
      realCovectorWedge (fderiv ℝ (localBlowupCutoff b ∘ northBlowupFrom) v) (localBlowupAngularChart northBlowupFrom v) +
        localBlowupCutoff b (northBlowupFrom v) • localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom v :=
  localBlowupCompactTwoForm_chart b northBlowupFrom v ((northBlowupFrom_smooth v).mdifferentiableAt (by simp))

theorem localBlowupCompactTwoForm_south_chart (b : ℝ) (v : ℂ × ℂ) :
    localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom v =
      realCovectorWedge (fderiv ℝ (localBlowupCutoff b ∘ southBlowupFrom) v) (localBlowupAngularChart southBlowupFrom v) +
        localBlowupCutoff b (southBlowupFrom v) • localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom v :=
  localBlowupCompactTwoForm_chart b southBlowupFrom v ((southBlowupFrom_smooth v).mdifferentiableAt (by simp))

end KnotHolonomy.Dots.Development.ImmersedCobordism
