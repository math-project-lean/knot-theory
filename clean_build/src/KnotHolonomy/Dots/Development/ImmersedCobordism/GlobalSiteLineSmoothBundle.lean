import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineBundleCore

/-! # Actual real smooth atlas on the generated global complex line bundle -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteLineRealTransition (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) (q : GlobalBlowup d) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℂ (globalSiteLineTransitionCoefficient d y i j q)

theorem globalSiteLineTrivialization_real_transition (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) (q : GlobalBlowup d)
    (hq : q ∈ (globalSiteLineTrivialization d y i).baseSet ∩ (globalSiteLineTrivialization d y j).baseSet) :
    ((globalSiteLineTrivialization d y i).coordChangeL ℝ
      (globalSiteLineTrivialization d y j) q).toContinuousLinearMap =
        globalSiteLineRealTransition d y i j q := by
  apply ContinuousLinearMap.ext
  intro z
  change (globalSiteLineTrivialization d y i).coordChangeL ℝ
    (globalSiteLineTrivialization d y j) q z = _
  rw [Bundle.Trivialization.coordChangeL_apply' (R := ℝ) _ _ hq]
  change globalSiteLineTransitionCoefficient d y ((globalSiteLineCore d y).indexAt q) j q *
    (globalSiteLineTransitionCoefficient d y i ((globalSiteLineCore d y).indexAt q) q * z) =
      globalSiteLineTransitionCoefficient d y i j q * z
  rw [← mul_assoc, globalSiteLineTransitionCoefficient_comp d y i
    ((globalSiteLineCore d y).indexAt q) j q hq.1 ((globalSiteLineCore d y).mem_baseSet_at q) hq.2]

theorem globalSiteLineRealTransition_smoothOn (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (globalSiteLineRealTransition d y i j)
      (globalSiteLineBaseSet d y i ∩ globalSiteLineBaseSet d y j) :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)).contDiff.contMDiff.comp_contMDiffOn
    (globalSiteLineTransitionCoefficient_smoothOn d y i j)

theorem globalSiteLineTrivialization_real_transition_smoothOn (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun q => ((globalSiteLineTrivialization d y i).coordChangeL ℝ
        (globalSiteLineTrivialization d y j) q).toContinuousLinearMap)
      ((globalSiteLineTrivialization d y i).baseSet ∩ (globalSiteLineTrivialization d y j).baseSet) :=
  (globalSiteLineRealTransition_smoothOn d y i j).congr
    (fun q hq => globalSiteLineTrivialization_real_transition d y i j q hq)

instance globalSiteLineRealVectorBundle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    VectorBundle ℝ ℂ (GlobalSiteLineFiber d y) where
  trivialization_linear' := by
    intro e he
    obtain ⟨i,rfl⟩ := (show e ∈ range (globalSiteLineTrivialization d y) from MemTrivializationAtlas.out (e := e))
    exact globalSiteLineTrivialization_linear_real d y i
  continuousOn_coordChange' := by
    intro e e' he he'
    obtain ⟨i,rfl⟩ := (show e ∈ range (globalSiteLineTrivialization d y) from MemTrivializationAtlas.out (e := e))
    obtain ⟨j,rfl⟩ := (show e' ∈ range (globalSiteLineTrivialization d y) from MemTrivializationAtlas.out (e := e'))
    exact (globalSiteLineTrivialization_real_transition_smoothOn d y i j).continuousOn

instance globalSiteLineContMDiffVectorBundle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiffVectorBundle ∞ ℂ (GlobalSiteLineFiber d y) (𝓡∂ 4) where
  contMDiffOn_coordChangeL := by
    intro e e' he he'
    obtain ⟨i,rfl⟩ := (show e ∈ range (globalSiteLineTrivialization d y) from MemTrivializationAtlas.out (e := e))
    obtain ⟨j,rfl⟩ := (show e' ∈ range (globalSiteLineTrivialization d y) from MemTrivializationAtlas.out (e := e'))
    exact globalSiteLineTrivialization_real_transition_smoothOn d y i j

end KnotHolonomy.Dots.Development.ImmersedCobordism
