import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrameRegularity

/-! Actual local angular lift of the longitudinal circle; no arclength parameter is substituted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Translation in the real angular parameter is the actual circle flow through the translated point. -/
theorem tubeAngularCurve_translate (s : Circle) (t : ℝ) :
    DiagramReparametrization.angularCurve (DiagramReparametrization.angularCurve s t) =
      DiagramReparametrization.angularCurve s ∘ (fun r : ℝ => t + r) := by
  funext r
  simp [DiagramReparametrization.angularCurve, Circle.exp_add, mul_assoc]

/-- The derivative of the literal angular covering map is the genuine angular tangent at every parameter. -/
theorem tubeAngularCurve_mfderiv_one (s : Circle) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (DiagramReparametrization.angularCurve s) t 1 =
      DiagramReparametrization.angularDirection (DiagramReparametrization.angularCurve s t) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => t + r) 0 := by
    have h : DifferentiableAt ℝ (fun r : ℝ => t + r) 0 := by fun_prop
    exact h.mdifferentiableAt
  have hd := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1) (0 : ℝ)
    ((DiagramReparametrization.angularCurve_contMDiff s).mdifferentiable (by simp) t) hf
    (show (fun r : ℝ => t + r) 0 = t from add_zero t) (1 : ℝ)
  have ht : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => t + r) 0 1 = 1 := by
    rw [mfderiv_eq_fderiv]
    simp
    rfl
  rw [ht] at hd
  have he : mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      (DiagramReparametrization.angularCurve s ∘ (fun r : ℝ => t + r)) 0 1 =
      DiagramReparametrization.angularDirection (DiagramReparametrization.angularCurve s t) := by
    rw [← tubeAngularCurve_translate]
    rfl
  exact hd.symm.trans he

/-- Full derivative in the one real angular direction. -/
theorem tubeAngularCurve_mfderiv (s : Circle) (t u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (DiagramReparametrization.angularCurve s) t u =
      u • DiagramReparametrization.angularDirection (DiagramReparametrization.angularCurve s t) := by
  have h := congrArg (fun v => u • v) (tubeAngularCurve_mfderiv_one s t)
  simpa only [← map_smul, smul_eq_mul, mul_one] using h

end KnotHolonomy.Dots.Development.SphereIntegration
