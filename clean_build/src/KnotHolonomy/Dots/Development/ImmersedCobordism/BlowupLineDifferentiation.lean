import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLineProjectedConnection

/-! # Actual bilinear differential rules on the blow-up -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem blowup_mvfderiv_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (f : LocalBlowup → E) (g : LocalBlowup → F) (x : LocalBlowup)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, F) g x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun q => B (f q) (g q)) x v =
      B (f x) (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) +
        B (mvfderiv 𝓘(ℝ, ℂ × ℂ) f x v) (g x) := by
  have hk := B.isBoundedBilinearMap.hasFDerivAt (f x, g x)
  have hc := mvfderiv_comp x hk.differentiableAt.mdifferentiableAt (hf.prodMk_space hg)
  rw [mvfderiv_eq_fderiv, hk.fderiv] at hc
  have hd := congrArg (fun L => L v) hc
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hprod : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E × F) (fun q => (f q, g q)) x =
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) f x).prod
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, F) g x) := by
    convert! mfderiv_prodMk hf hg <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  rw [hprod] at hd
  exact hd

end KnotHolonomy.Dots.Development.ImmersedCobordism
