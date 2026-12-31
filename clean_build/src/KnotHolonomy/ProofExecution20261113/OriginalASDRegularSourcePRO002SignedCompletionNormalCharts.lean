import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartReselection
open Pro002Resume.ChartReselection
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionNormalCharts

section LocalSmoothTransport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace N] [ChartedSpace H N]

theorem contMDiffOn_into_selectedCharts_model
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : N → M) (U : Set N) (hf : ContMDiffOn J 𝓘(ℝ,E) ∞ f U) :
    letI := selectedCharts choose hSource hAtlas
    ContMDiffOn J 𝓘(ℝ,E) ∞ f U := by
  have hlocal (x : N) (hx : x ∈ U) :
      ContinuousWithinAt f U x ∧ ContMDiffWithinAt J 𝓘(ℝ,E) ∞
        ((choose (f x)).extend 𝓘(ℝ,E) ∘ f) U x :=
    (contMDiffWithinAt_iff_target_of_mem_maximalAtlas
      (hAtlas (f x)) (hSource (f x))).mp (hf x hx)
  letI := selectedCharts choose hSource hAtlas
  intro x hx
  exact contMDiffWithinAt_iff_target.mpr (hlocal x hx)

theorem contMDiffOn_from_selectedCharts_model
    (choose : M → OpenPartialHomeomorph M E)
    (hSource : ∀ q, q ∈ (choose q).source)
    (hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (f : M → N) (U : Set M) (hf : ContMDiffOn 𝓘(ℝ,E) J ∞ f U) :
    letI := selectedCharts choose hSource hAtlas
    ContMDiffOn 𝓘(ℝ,E) J ∞ f U := by
  have hlocal (x : M) (hx : x ∈ U) :
      ContMDiffWithinAt 𝓘(ℝ,E) J ∞
        (f ∘ ((choose x).extend 𝓘(ℝ,E)).symm)
        (((choose x).extend 𝓘(ℝ,E)).symm ⁻¹' U ∩ range 𝓘(ℝ,E))
        ((choose x).extend 𝓘(ℝ,E) x) :=
    (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (hAtlas x) (hSource x)).mp (hf x hx)
  letI := selectedCharts choose hSource hAtlas
  intro x hx
  exact contMDiffWithinAt_iff_source.mpr (hlocal x hx)

end LocalSmoothTransport

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

/-- The original actual normal-chart map, with both smoothness directions
transported to the newly constructed Completion.Geometry. Its surface
equation and its complete original source/target remain unchanged. -/
def signCompletionNormalChart (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.AdaptedNormalChart (signCompletionGeometry G s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let choose := selectedChart (E := Model 4) s
  have hSource : ∀ q, q ∈ (choose q).source := fun q => by simp [choose]
  have hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) :=
    selectedChart_mem_maximalAtlas (E := Model 4) s
  exact {
    chart := C.chart
    smooth := contMDiffOn_into_selectedCharts_model (𝓡 4)
      choose hSource hAtlas C.chart C.chart.source C.smooth
    smooth_inverse := contMDiffOn_from_selectedCharts_model (𝓡 4)
      choose hSource hAtlas C.chart.symm C.chart.target C.smooth_inverse
    surface_iff := C.surface_iff }

theorem signCompletionNormalChart_same_chart (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) (C : ASDGeometry.AdaptedNormalChart G) :
    (signCompletionNormalChart G s C).chart = C.chart := rfl

theorem signCompletionNormalChart_same_original_point (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) (C : ASDGeometry.AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬(z.ofLp 2 = 0 ∧ z.ofLp 3 = 0)) :
    ASDGeometry.normalChartPoint (signCompletionGeometry G s) (signCompletionNormalChart G s C) z hz hn =
      ASDGeometry.normalChartPoint G C z hz hn := rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionNormalCharts
