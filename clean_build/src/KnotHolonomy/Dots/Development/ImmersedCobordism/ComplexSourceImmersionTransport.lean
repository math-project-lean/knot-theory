import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularDiffeomorph

/-! # Actual normal-form transport for the retained complex-oriented sphere source -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Codomain restriction retains the actual strong charts; no immersion of a new map is assumed. -/
theorem complex_source_immersion_restrict_target
    {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace ℂ S] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold (𝓡∂ 4) ∞ N]
    (V : TopologicalSpace.Opens N) {f : S → V} (q : S) (hf : ContinuousAt f q)
    (h : IsImmersionAtOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (Subtype.val ∘ f) q) :
    IsImmersionAtOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f q := by
  let c := h.codChart.subtypeRestr (show Nonempty V from ⟨f q⟩)
  have hq : f q ∈ c.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact h.mem_codChart_source
  apply IsImmersionAtOfComplement.mk_of_continuousAt hf h.equiv h.domChart c
    h.mem_domChart_source hq h.domChart_mem_maximalAtlas
    (halfspace_chart_restrict_mem_maximalAtlas h.codChart h.codChart_mem_maximalAtlas V ⟨f q⟩)
  intro u hu
  exact h.writtenInCharts hu

/-- Postcompose a strong immersion with a proved actual smooth open piece embedding. -/
theorem complex_source_immersion_postcompose_open
    {S M N : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ S] [ChartedSpace (EuclideanHalfSpace 4) M]
    [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ N]
    {f : M → N} (hf : IsOpenEmbedding f)
    (hcharts : ∀ x : M, (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding hf ∈
      IsManifold.maximalAtlas (𝓡∂ 4) ∞ N)
    {g : S → M} (q : S) (h : IsImmersionAtOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ g q) :
    IsImmersionAtOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (f ∘ g) q := by
  let c := h.codChart.lift_openEmbedding hf
  apply IsImmersionAtOfComplement.mk_of_continuousAt (hf.continuous.continuousAt.comp h.continuousAt)
    h.equiv h.domChart c h.mem_domChart_source ⟨g q, h.mem_codChart_source, rfl⟩
    h.domChart_mem_maximalAtlas
    (halfspace_chart_lift_mem_maximalAtlas hf hcharts h.codChart h.codChart_mem_maximalAtlas)
  intro u hu
  change (𝓡∂ 4) (c (f (g ((h.domChart.extend 𝓘(ℝ, ℂ)).symm u)))) = h.equiv (u, 0)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact h.writtenInCharts hu

end KnotHolonomy.Dots.Development.ImmersedCobordism
