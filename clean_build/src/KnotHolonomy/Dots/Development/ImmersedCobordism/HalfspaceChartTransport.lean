import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformCollars

/-! # Transport of actual half-space normal-form charts through proved open pieces -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Restrict any proved maximal-atlas chart to an actual nonempty open subset. -/
theorem halfspace_chart_restrict_mem_maximalAtlas {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    e.subtypeRestr hU ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ U := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [e.subtypeRestr_source hU]
    change ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ (e ∘ (Subtype.val : U → M)) (Subtype.val ⁻¹' e.source)
    exact (contMDiffOn_of_mem_maximalAtlas he).comp
      (contMDiff_subtype_val (U := U)).contMDiffOn (fun _ hx => hx)
  · have hv : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞
        (Subtype.val ∘ (e.subtypeRestr hU).symm) (e.subtypeRestr hU).target := by
      apply ((contMDiffOn_symm_of_mem_maximalAtlas he).mono (e.subtypeRestr_target_subset hU)).congr
      intro u hu
      exact e.subtypeRestr_symm_apply hU hu
    intro u hu
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp (hv u hu)

/-- A concrete smooth open embedding with the proved smooth image inverse transports every chart. -/
theorem halfspace_chart_lift_mem_maximalAtlas
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ N]
    {f : M → N} (hf : IsOpenEmbedding f)
    (hcharts : ∀ x : M, (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding hf ∈
      IsManifold.maximalAtlas (𝓡∂ 4) ∞ N)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 4))
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ M) :
    e.lift_openEmbedding hf ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ N := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rintro z ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    let q : HalfspaceOpenEmbedding.imageOpen hf := HalfspaceOpenEmbedding.imageHomeomorph hf x
    apply (contMDiffAt_subtype_iff (U := HalfspaceOpenEmbedding.imageOpen hf) (x := q)).mp
    have heq : (fun y : HalfspaceOpenEmbedding.imageOpen hf => e.lift_openEmbedding hf y.val) =
        e ∘ (HalfspaceOpenEmbedding.imageHomeomorph hf).symm := by
      funext y
      rw [← HalfspaceOpenEmbedding.imageHomeomorph_inverse_value hf y]
      exact e.lift_openEmbedding_apply hf
    rw [heq]
    have hpoint : (HalfspaceOpenEmbedding.imageHomeomorph hf).symm q = x :=
      (HalfspaceOpenEmbedding.imageHomeomorph hf).symm_apply_apply x
    apply (contMDiffAt_of_mem_maximalAtlas he ?_).comp q
      (HalfspaceOpenEmbedding.inverse_smooth hf hcharts q)
    rwa [hpoint]
  · exact (HalfspaceOpenEmbedding.smooth hf hcharts).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)

/-- A chart on an actual open subset also gives a compatible chart on the full manifold. -/
theorem halfspace_open_chart_lift_mem_maximalAtlas {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] (U : TopologicalSpace.Opens M)
    (e : OpenPartialHomeomorph U (EuclideanHalfSpace n))
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ U) :
    e.lift_openEmbedding U.isOpen.isOpenEmbedding_subtypeVal ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rintro z ⟨q, hq, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := U) (x := q)).mp
    have heq : (fun y : U => e.lift_openEmbedding U.isOpen.isOpenEmbedding_subtypeVal y.val) = e := by
      funext y
      exact e.lift_openEmbedding_apply _
    rw [heq]
    exact contMDiffAt_of_mem_maximalAtlas he hq
  · exact (contMDiff_subtype_val (U := U)).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)

end KnotHolonomy.Dots.Development.ImmersedCobordism
