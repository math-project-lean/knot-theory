import Pro002Resume.ChartDiffeomorph

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002Resume.ChartReselection

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

variable {F H N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H)
  [TopologicalSpace N] [ChartedSpace H N]

/-- The original source model may have boundary, as the actual ambient core
and seam models do. Only the ambient target charts are reselected. -/
theorem contMDiff_into_selectedCharts_model
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (hf : ContMDiff J 𝓘(ℝ,E) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    ContMDiff J 𝓘(ℝ,E) ∞ f := by
  have hlocal (x : N) :
      ContinuousAt f x ∧ ContMDiffWithinAt J 𝓘(ℝ,E) ∞
        ((choose (f x)).extend 𝓘(ℝ,E) ∘ f) univ x := by
    simpa only [continuousWithinAt_univ] using
      (contMDiffWithinAt_iff_target_of_mem_maximalAtlas
        (s := univ) (f := f) (hAtlas (f x)) (hSource (f x))).mp (hf x)
  letI := selectedCharts choose hSource hAtlas
  intro x
  exact contMDiffAt_iff_target.mpr (hlocal x)

theorem contMDiff_from_selectedCharts_model
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : M → N) (hf : ContMDiff 𝓘(ℝ,E) J ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    ContMDiff 𝓘(ℝ,E) J ∞ f := by
  have hlocal (x : M) :
      ContMDiffWithinAt 𝓘(ℝ,E) J ∞
        (f ∘ ((choose x).extend 𝓘(ℝ,E)).symm) (range 𝓘(ℝ,E))
        ((choose x).extend 𝓘(ℝ,E) x) := by
    simpa only [preimage_univ, univ_inter] using
      (contMDiffWithinAt_iff_source_of_mem_maximalAtlas
        (s := univ) (f := f) (hAtlas x) (hSource x)).mp (hf x)
  letI := selectedCharts choose hSource hAtlas
  intro x
  exact contMDiffAt_iff_source.mpr (hlocal x)

theorem isImmersion_into_selectedCharts_model
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (hf : Manifold.IsImmersion J 𝓘(ℝ,E) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    Manifold.IsImmersion J 𝓘(ℝ,E) ∞ f := by
  let Φ := identityDiffeomorph choose hSource hAtlas
  have hNew := selectedCharts_isManifold choose hSource hAtlas
  let cNew := @selectedCharts E M _ _ _ cOld choose hSource hAtlas
  exact @Manifold.IsImmersion.comp_diffeomorph ℝ _ F E _ _ _ _ H _ E _
    J 𝓘(ℝ,E) N _ _ M _ cOld ∞ f M _ cNew hNew hf Φ

theorem isSmoothEmbedding_into_selectedCharts_model
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (hf : Manifold.IsSmoothEmbedding J 𝓘(ℝ,E) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    Manifold.IsSmoothEmbedding J 𝓘(ℝ,E) ∞ f := by
  have hi := isImmersion_into_selectedCharts_model J choose hSource hAtlas f hf.isImmersion
  have he := hf.isEmbedding
  letI := selectedCharts choose hSource hAtlas
  exact ⟨hi, he⟩

end Pro002Resume.ChartReselection
