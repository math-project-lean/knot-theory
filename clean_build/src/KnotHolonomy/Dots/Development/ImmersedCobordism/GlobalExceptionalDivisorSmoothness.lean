import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalDivisorSection

/-! # Genuine smoothness and the fixed exterior frame of the divisor section -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalExceptionalDivisorSection_smoothAt_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    ContMDiffAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineSectionTotal d y (globalExceptionalDivisorSection d y)) q := by
  let i := (globalSiteLineCore d y).indexAt q
  have hi : q ∈ globalSiteLineBaseSet d y i := (globalSiteLineCore d y).mem_baseSet_at q
  have hframe := globalSiteLineFrame_value_smoothAt d y i q hq hi
  have hval := (localExceptionalDivisorSection_value_smooth (globalFormCutoffParameter d y)
    (globalFormCutoffParameter_pos d y) (globalFormSiteInverse d y q)).comp q
      (globalFormSiteInverse_smoothAt d y q hq)
  have hcoef := (physicalHermitianBilinear.contDiff.contMDiff.contMDiffAt.comp q hframe).clm_apply hval
  apply ((globalSiteLineTrivialization d y i).contMDiffAt_iff
    (show globalSiteLineSectionTotal d y (globalExceptionalDivisorSection d y) q ∈
      (globalSiteLineTrivialization d y i).source from hi)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply hcoef.congr_of_eventuallyEq
  filter_upwards [(globalLocalSiteImage d y).isOpen.mem_nhds hq,
    (globalSiteLineBaseSet_isOpen d y i).mem_nhds hi] with z hz hzi
  exact globalExceptionalDivisorSection_coordinate d y i z hz hzi

theorem globalExceptionalDivisorSection_smoothAt_exterior (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    ContMDiffAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineSectionTotal d y (globalExceptionalDivisorSection d y)) q := by
  apply (globalSiteLineExteriorUnit_smoothAt d y q he).congr_of_eventuallyEq
  filter_upwards [(globalSiteLineBaseSet_isOpen d y none).mem_nhds he] with z hz
  exact congrArg (fun v : GlobalSiteLineFiber d y z => (⟨z,v⟩ : GlobalSiteLineTotal d y))
    (globalExceptionalDivisorSection_exterior d y z hz)

theorem globalExceptionalDivisorSection_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineSectionTotal d y (globalExceptionalDivisorSection d y)) := by
  intro q
  by_cases hq : q ∈ globalLocalSiteImage d y
  · exact globalExceptionalDivisorSection_smoothAt_local d y q hq
  · exact globalExceptionalDivisorSection_smoothAt_exterior d y q
      (fun h => hq (globalFormSiteRegion_subset_image d y h))

theorem globalExceptionalDivisorSection_exterior_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineHermitian d y q (globalExceptionalDivisorSection d y q) (globalExceptionalDivisorSection d y q) = 1 := by
  rw [globalExceptionalDivisorSection_exterior d y q he]
  exact globalSiteLineExteriorUnit_hermitian d y q he

theorem globalExceptionalDivisorSection_exterior_parallel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineConnection d y (globalExceptionalDivisorSection d y) q = 0 := by
  have hEq : ∀ᶠ z in 𝓝 q, globalExceptionalDivisorSection d y z = globalSiteLineExteriorUnit d y z := by
    filter_upwards [(globalSiteLineBaseSet_isOpen d y none).mem_nhds he] with z hz
    exact globalExceptionalDivisorSection_exterior d y z hz
  have hc := (globalSiteLineConnection d y).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((globalExceptionalDivisorSection_smooth d y q).mdifferentiableAt (by simp))
    ((globalSiteLineExteriorUnit_smoothAt d y q he).mdifferentiableAt (by simp)) univ_mem hEq
  rw [hc]
  exact globalSiteLineExteriorUnit_parallel d y q he

end KnotHolonomy.Dots.Development.ImmersedCobordism
