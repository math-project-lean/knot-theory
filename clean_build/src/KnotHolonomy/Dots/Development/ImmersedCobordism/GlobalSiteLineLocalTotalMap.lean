import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineLocalComparison

/-! # A genuine smooth forward comparison into the actual local line total space -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalSiteLineLocalTotalMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteLineTotal d y) : BlowupLineTotal :=
  ⟨globalFormSiteInverse d y p.proj,
    if hq : p.proj ∈ globalLocalSiteImage d y then globalSiteLineFiberToLocal d y p.proj hq p.snd else 0⟩

theorem globalSiteLineLocalTotalMap_value (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteLineTotal d y) :
    (globalSiteLineLocalTotalMap d y p).snd.val = globalSiteLineLocalValue d y p := by
  unfold globalSiteLineLocalTotalMap globalSiteLineLocalValue
  dsimp only
  split_ifs <;> rfl

theorem globalSiteLineLocalTotalMap_smoothAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteLineTotal d y) (hp : p.proj ∈ globalLocalSiteImage d y) :
    ContMDiffAt ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineLocalTotalMap d y) p := by
  have hbase := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓡∂ 4) (n := ∞) (GlobalSiteLineFiber d y)
  have hproj := (globalFormSiteInverse_smoothAt d y p.proj hp).comp p (hbase p)
  have hvalue := globalSiteLineLocalValue_smoothAt d y p hp
  rcases localBlowupCharts_cover (globalFormSiteInverse d y p.proj) with hn | hs
  · apply ((blowupLineTrivialization false).contMDiffAt_iff
      (show globalSiteLineLocalTotalMap d y p ∈ (blowupLineTrivialization false).source from hn)).mpr
    refine ⟨hproj, ?_⟩
    have he : (fun q => ((blowupLineTrivialization false) (globalSiteLineLocalTotalMap d y q)).2) =
        fun q => (globalSiteLineLocalValue d y q).1 := by
      funext q
      exact congrArg Prod.fst (globalSiteLineLocalTotalMap_value d y q)
    rw [he]
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp p hvalue
  · apply ((blowupLineTrivialization true).contMDiffAt_iff
      (show globalSiteLineLocalTotalMap d y p ∈ (blowupLineTrivialization true).source from hs)).mpr
    refine ⟨hproj, ?_⟩
    have he : (fun q => ((blowupLineTrivialization true) (globalSiteLineLocalTotalMap d y q)).2) =
        fun q => (globalSiteLineLocalValue d y q).2 := by
      funext q
      exact congrArg Prod.snd (globalSiteLineLocalTotalMap_value d y q)
    rw [he]
    exact (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp p hvalue

end KnotHolonomy.Dots.Development.ImmersedCobordism
