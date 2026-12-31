import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceChartTransport

/-! # Strong normal-form transport for actual open subsets and glued open pieces -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Restrict the domain of an actual strong immersion to an actual open source subset. -/
theorem halfspace_immersion_restrict_source
    {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ N]
    (U : TopologicalSpace.Opens S) {f : S → N} (q : U)
    (h : IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ f q.val) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (f ∘ Subtype.val : U → N) q := by
  let c := h.domChart.subtypeRestr (show Nonempty U from ⟨q⟩)
  have hq : q ∈ c.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact h.mem_domChart_source
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (h.continuousAt.comp continuous_subtype_val.continuousAt) h.equiv c h.codChart hq
    h.mem_codChart_source
    (halfspace_chart_restrict_mem_maximalAtlas h.domChart h.domChart_mem_maximalAtlas U ⟨q⟩)
    h.codChart_mem_maximalAtlas
  intro u hu
  have hu' : (𝓡∂ 2).symm u ∈ c.target ∧ u ∈ range (𝓡∂ 2) := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  have hi : (c.symm ((𝓡∂ 2).symm u)).val = h.domChart.symm ((𝓡∂ 2).symm u) :=
    h.domChart.subtypeRestr_symm_apply ⟨q⟩ hu'.1
  change (𝓡∂ 4) (h.codChart (f (c.symm ((𝓡∂ 2).symm u)).val)) = h.equiv (u, 0)
  rw [hi]
  apply h.writtenInCharts
  rw [OpenPartialHomeomorph.extend_target]
  exact ⟨h.domChart.subtypeRestr_target_subset ⟨q⟩ hu'.1, hu'.2⟩

/-- An actual local strong normal form on an open source neighborhood is a full-source one. -/
theorem halfspace_immersion_of_source_restriction
    {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ N]
    (U : TopologicalSpace.Opens S) {f : S → N} (q : U) (hf : ContinuousAt f q.val)
    (h : IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (f ∘ Subtype.val : U → N) q) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ f q.val := by
  let c := h.domChart.lift_openEmbedding U.isOpen.isOpenEmbedding_subtypeVal
  apply IsImmersionAtOfComplement.mk_of_continuousAt hf h.equiv c h.codChart
    ⟨q, h.mem_domChart_source, rfl⟩ h.mem_codChart_source
    (halfspace_open_chart_lift_mem_maximalAtlas U h.domChart h.domChart_mem_maximalAtlas)
    h.codChart_mem_maximalAtlas
  intro u hu
  exact h.writtenInCharts hu

/-- Codomain restriction retains the actual strong charts; no immersion of a new map is assumed. -/
theorem halfspace_immersion_restrict_target
    {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ N]
    (V : TopologicalSpace.Opens N) {f : S → V} (q : S) (hf : ContinuousAt f q)
    (h : IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (Subtype.val ∘ f) q) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ f q := by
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
theorem halfspace_immersion_postcompose_open
    {S M N : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 4) M]
    [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ N]
    {f : M → N} (hf : IsOpenEmbedding f)
    (hcharts : ∀ x : M, (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding hf ∈
      IsManifold.maximalAtlas (𝓡∂ 4) ∞ N)
    {g : S → M} (q : S) (h : IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ g q) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (f ∘ g) q := by
  let c := h.codChart.lift_openEmbedding hf
  apply IsImmersionAtOfComplement.mk_of_continuousAt (hf.continuous.continuousAt.comp h.continuousAt)
    h.equiv h.domChart c h.mem_domChart_source ⟨g q, h.mem_codChart_source, rfl⟩
    h.domChart_mem_maximalAtlas
    (halfspace_chart_lift_mem_maximalAtlas hf hcharts h.codChart h.codChart_mem_maximalAtlas)
  intro u hu
  change (𝓡∂ 4) (c (f (g ((h.domChart.extend (𝓡∂ 2)).symm u)))) = h.equiv (u, 0)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact h.writtenInCharts hu

end KnotHolonomy.Dots.Development.ImmersedCobordism
