import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Actual real manifold bilinear differential rules for global bundle connections -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem lineConnection_mvfderiv_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (f : M → E) (g : M → F) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ, E) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun q => B (f q) (g q)) x v =
      B (f x) (mvfderiv I g x v) +
        B (mvfderiv I f x v) (g x) := by
  have hk := B.isBoundedBilinearMap.hasFDerivAt (f x, g x)
  have hc := mvfderiv_comp x hk.differentiableAt.mdifferentiableAt (hf.prodMk_space hg)
  rw [mvfderiv_eq_fderiv, hk.fderiv] at hc
  have hd := congrArg (fun L => L v) hc
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hprod : mfderiv I 𝓘(ℝ, E × F) (fun q => (f q, g q)) x =
      (mfderiv I 𝓘(ℝ, E) f x).prod
        (mfderiv I 𝓘(ℝ, F) g x) := by
    convert! mfderiv_prodMk hf hg <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  rw [hprod] at hd
  exact hd

theorem lineConnection_mvfderiv_congr (f g : M → F) (x : M) (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
