import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002Resume.ChartReselection

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A pointwise selector in the old maximal atlas. No measurability is assumed. -/
def selectedCharts
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ChartedSpace E M where
  atlas := IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  chartAt := choose
  mem_chart_source := hSource
  chart_mem_atlas := hAtlas

theorem selectedCharts_isManifold
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    letI := selectedCharts choose hSource hAtlas
    IsManifold 𝓘(ℝ,E) ∞ M := by
  have hc (e e' : OpenPartialHomeomorph M E)
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
      (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
      e.symm.trans e' ∈ contDiffGroupoid ∞ 𝓘(ℝ,E) :=
    IsManifold.compatible_of_mem_maximalAtlas he he'
  letI := selectedCharts choose hSource hAtlas
  exact { compatible := fun {e e'} he he' => hc e e' he he' }

theorem selectedCharts_chartAt
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (q : M) :
    letI := selectedCharts choose hSource hAtlas
    chartAt E q = choose q := rfl

variable {F N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Every old smooth map remains smooth when only the domain selector changes.
This is a structural transport lemma, not a construction of a new ASD Raw. -/
theorem contMDiff_from_selectedCharts
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : M → N) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  have hlocal (x : M) :
      ContMDiffWithinAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
        (f ∘ ((choose x).extend 𝓘(ℝ,E)).symm) (range 𝓘(ℝ,E))
        ((choose x).extend 𝓘(ℝ,E) x) := by
    simpa only [preimage_univ, univ_inter] using
      (contMDiffWithinAt_iff_source_of_mem_maximalAtlas
        (s := univ) (f := f) (hAtlas x) (hSource x)).mp (hf x)
  letI := selectedCharts choose hSource hAtlas
  intro x
  apply contMDiffAt_iff_source.mpr
  exact hlocal x

/-- Every old smooth map remains smooth when only the codomain selector changes. -/
theorem contMDiff_into_selectedCharts
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) :
    letI := selectedCharts choose hSource hAtlas
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := by
  have hlocal (x : N) :
      ContinuousAt f x ∧ ContMDiffWithinAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞
        ((choose (f x)).extend 𝓘(ℝ,E) ∘ f) univ x := by
    simpa only [continuousWithinAt_univ] using
      (contMDiffWithinAt_iff_target_of_mem_maximalAtlas
        (s := univ) (f := f) (hAtlas (f x)) (hSource (f x))).mp (hf x)
  letI := selectedCharts choose hSource hAtlas
  intro x
  apply contMDiffAt_iff_target.mpr
  exact hlocal x

end Pro002Resume.ChartReselection
