import Pro002Resume.ChartReselection
import Mathlib.Geometry.Manifold.SmoothEmbedding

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

/-- The actual identity diffeomorphism between the old and reselected structures.
Both charted-space arguments are explicit and deliberately different. -/
def identityDiffeomorph
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    @Diffeomorph ℝ _ E _ _ E _ _ E _ E _ 𝓘(ℝ,E) 𝓘(ℝ,E)
      M _ cOld M _ (selectedCharts choose hSource hAtlas) ∞ := by
  exact @Diffeomorph.mk ℝ _ E _ _ E _ _ E _ E _ 𝓘(ℝ,E) 𝓘(ℝ,E)
    M _ cOld M _ (selectedCharts choose hSource hAtlas) ∞ (Equiv.refl M)
    (@contMDiff_into_selectedCharts E M _ _ _ cOld
      E M _ _ _ cOld _ choose hSource hAtlas id contMDiff_id)
    (@contMDiff_from_selectedCharts E M _ _ _ cOld
      E M _ _ _ cOld _ choose hSource hAtlas id contMDiff_id)

@[simp] theorem identityDiffeomorph_apply
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (q : M) :
    identityDiffeomorph choose hSource hAtlas q = q := rfl

variable {F N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

/-- All original immersions into the ambient manifold survive the reselection. -/
theorem isImmersion_into_selectedCharts
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (hf : Manifold.IsImmersion 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    Manifold.IsImmersion 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := by
  let Φ := identityDiffeomorph choose hSource hAtlas
  have hNew := selectedCharts_isManifold choose hSource hAtlas
  let cNew := @selectedCharts E M _ _ _ cOld choose hSource hAtlas
  exact @Manifold.IsImmersion.comp_diffeomorph ℝ _ F E _ _ _ _ F _ E _
    𝓘(ℝ,F) 𝓘(ℝ,E) N _ _ M _ cOld ∞ f M _ cNew hNew hf Φ

/-- The smooth surface embedding condition also transports, with the same map. -/
theorem isSmoothEmbedding_into_selectedCharts
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := by
  have hi := isImmersion_into_selectedCharts choose hSource hAtlas f hf.isImmersion
  have he := hf.isEmbedding
  letI := selectedCharts choose hSource hAtlas
  exact ⟨hi, he⟩

end Pro002Resume.ChartReselection
