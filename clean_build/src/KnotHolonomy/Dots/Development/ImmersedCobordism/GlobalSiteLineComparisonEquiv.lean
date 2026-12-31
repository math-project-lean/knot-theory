import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLinePullbackLifts

/-! # The actual fiberwise total-space equivalence over the unchanged open site image -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalSiteLineComparisonFiber (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : GlobalSiteRestrictedFiber d y q ≃L[ℂ] GlobalSitePulledLocalFiber d y q :=
  globalSiteLineFiberToLocal d y q.val q.property

def globalSiteLineComparisonEquiv (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    GlobalSiteRestrictedTotal d y ≃ GlobalSitePulledLocalTotal d y where
  toFun p := ⟨p.proj, globalSiteLineComparisonFiber d y p.proj p.snd⟩
  invFun p := ⟨p.proj, (globalSiteLineComparisonFiber d y p.proj).symm p.snd⟩
  left_inv p := by
    cases p with
    | mk q v =>
      change (⟨q, (globalSiteLineComparisonFiber d y q).symm (globalSiteLineComparisonFiber d y q v)⟩ :
        GlobalSiteRestrictedTotal d y) = ⟨q,v⟩
      rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv p := by
    cases p with
    | mk q v =>
      change (⟨q, globalSiteLineComparisonFiber d y q ((globalSiteLineComparisonFiber d y q).symm v)⟩ :
        GlobalSitePulledLocalTotal d y) = ⟨q,v⟩
      rw [ContinuousLinearEquiv.apply_symm_apply]

theorem globalSiteLineComparisonEquiv_value (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteRestrictedTotal d y) :
    (globalSiteLineComparisonEquiv d y p).snd.val =
      globalSiteLineLocalValue d y (globalSiteRestrictedLift d y p) := by
  unfold globalSiteLineLocalValue
  rw [dite_eq_left (show (globalSiteRestrictedLift d y p).proj ∈ globalLocalSiteImage d y from p.proj.property)]
  rfl

theorem globalSiteLineComparisonEquiv_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞ (globalSiteLineComparisonEquiv d y) := by
  intro p
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓡∂ 4) (n := ∞) (GlobalSiteRestrictedFiber d y)
  have hvalue := globalSiteRestrictedLocalValue_smooth d y
  rcases localBlowupCharts_cover (globalLineImageCoordinates d y p.proj) with hn | hs
  · apply ((globalSitePulledLocalTrivialization d y false).contMDiffAt_iff
      (show globalSiteLineComparisonEquiv d y p ∈ (globalSitePulledLocalTrivialization d y false).source from hn)).mpr
    refine ⟨hp p, ?_⟩
    have he : (fun q => ((globalSitePulledLocalTrivialization d y false) (globalSiteLineComparisonEquiv d y q)).2) =
        fun q => (globalSiteLineLocalValue d y (globalSiteRestrictedLift d y q)).1 := by
      funext q
      exact congrArg Prod.fst (globalSiteLineComparisonEquiv_value d y q)
    rw [he]
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp p (hvalue p)
  · apply ((globalSitePulledLocalTrivialization d y true).contMDiffAt_iff
      (show globalSiteLineComparisonEquiv d y p ∈ (globalSitePulledLocalTrivialization d y true).source from hs)).mpr
    refine ⟨hp p, ?_⟩
    have he : (fun q => ((globalSitePulledLocalTrivialization d y true) (globalSiteLineComparisonEquiv d y q)).2) =
        fun q => (globalSiteLineLocalValue d y (globalSiteRestrictedLift d y q)).2 := by
      funext q
      exact congrArg Prod.snd (globalSiteLineComparisonEquiv_value d y q)
    rw [he]
    exact (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp p (hvalue p)

end KnotHolonomy.Dots.Development.ImmersedCobordism
