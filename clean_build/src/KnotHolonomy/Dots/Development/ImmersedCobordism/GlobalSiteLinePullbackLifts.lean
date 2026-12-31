import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineOpenPullbacks

/-! # Actual smooth total-space lifts of both comparison pullback bundles -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteRestrictedLift_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞ (globalSiteRestrictedLift d y) := by
  intro p
  let i := (globalSiteLineCore d y).indexAt p.proj.val
  have hi : p.proj.val ∈ globalSiteLineBaseSet d y i := (globalSiteLineCore d y).mem_baseSet_at p.proj.val
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓡∂ 4) (n := ∞) (GlobalSiteRestrictedFiber d y)
  have htriv := ((globalSiteRestrictedTrivialization d y i).contMDiffOn (IB := 𝓡∂ 4) (n := ∞)).contMDiffAt
    ((globalSiteRestrictedTrivialization d y i).open_source.mem_nhds hi)
  apply ((globalSiteLineTrivialization d y i).contMDiffAt_iff
    (show globalSiteRestrictedLift d y p ∈ (globalSiteLineTrivialization d y i).source from hi)).mpr
  exact ⟨((globalLineImageInclusion d y).contMDiff.comp hp) p, htriv.snd⟩

theorem globalSitePulledLocalLift_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞ (globalSitePulledLocalLift d y) := by
  intro p
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓡∂ 4) (n := ∞) (GlobalSitePulledLocalFiber d y)
  have hbase := ((globalLineImageCoordinates d y).contMDiff.comp hp) p
  rcases localBlowupCharts_cover (globalLineImageCoordinates d y p.proj) with hn | hs
  · have htriv := ((globalSitePulledLocalTrivialization d y false).contMDiffOn (IB := 𝓡∂ 4) (n := ∞)).contMDiffAt
      ((globalSitePulledLocalTrivialization d y false).open_source.mem_nhds hn)
    apply ((blowupLineTrivialization false).contMDiffAt_iff
      (show globalSitePulledLocalLift d y p ∈ (blowupLineTrivialization false).source from hn)).mpr
    exact ⟨hbase,htriv.snd⟩
  · have htriv := ((globalSitePulledLocalTrivialization d y true).contMDiffOn (IB := 𝓡∂ 4) (n := ∞)).contMDiffAt
      ((globalSitePulledLocalTrivialization d y true).open_source.mem_nhds hs)
    apply ((blowupLineTrivialization true).contMDiffAt_iff
      (show globalSitePulledLocalLift d y p ∈ (blowupLineTrivialization true).source from hs)).mpr
    exact ⟨hbase,htriv.snd⟩

theorem globalSitePulledLocalTotal_value_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : GlobalSitePulledLocalTotal d y => p.snd.val) :=
  blowupLineTotal_vector_smooth.comp (globalSitePulledLocalLift_smooth d y)

theorem globalSiteRestrictedLocalValue_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (globalSiteLineLocalValue d y ∘ globalSiteRestrictedLift d y) := by
  intro p
  exact (globalSiteLineLocalValue_smoothAt d y _ p.proj.property).comp p
    (globalSiteRestrictedLift_smooth d y p)

end KnotHolonomy.Dots.Development.ImmersedCobordism
