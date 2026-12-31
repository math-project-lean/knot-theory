import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalFormSupportGeometry

/-! # The literal site-image diffeomorphism in the old local complex model -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalLocalOpen_model_forward_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (id : globalLocalOpen d y → globalLocalOpen d y) := by
  apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
  have hs : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Subtype.val : globalLocalOpen d y → LocalBlowup) := contMDiff_subtype_val
  exact localBlowup_model_forward_smooth.comp hs

theorem globalLocalOpen_model_inverse_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (id : globalLocalOpen d y → globalLocalOpen d y) := by
  apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
  have hs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (Subtype.val : globalLocalOpen d y → LocalBlowup) := contMDiff_subtype_val
  exact localBlowup_model_inverse_smooth.comp hs

def globalLocalOpenModelChange (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Diffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (globalLocalOpen d y) (globalLocalOpen d y) ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := globalLocalOpen_model_forward_smooth d y
  contMDiff_invFun := globalLocalOpen_model_inverse_smooth d y

def globalFormSiteDiffeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Diffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (globalLocalOpen d y) (globalLocalSiteImage d y) ∞ :=
  (globalLocalOpenModelChange d y).trans (globalLocalSiteDiffeomorph d y)

theorem globalFormSiteDiffeomorph_value (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) : (globalFormSiteDiffeomorph d y x).val = globalLocalSiteInclusion d y x := rfl

theorem globalFormSiteDiffeomorph_inverse_value (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) :
    ((globalFormSiteDiffeomorph d y).symm q).val = globalFormSiteCoordinates d y q := rfl

theorem globalLocalSiteInclusion_complex_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (globalLocalSiteInclusion d y) :=
  (contMDiff_subtype_val (I := 𝓡∂ 4) (U := globalLocalSiteImage d y)).comp (globalFormSiteDiffeomorph d y).contMDiff

end KnotHolonomy.Dots.Development.ImmersedCobordism
