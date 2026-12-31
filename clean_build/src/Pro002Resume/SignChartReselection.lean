import Pro002Resume.SignChartTangent

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002Resume.SignChartReselection

open Pro002Resume.SignChartTangent

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Postcomposition of an original chart by either scalar sign belongs to the
same original maximal atlas. -/
theorem postcompose_mem_maximalAtlas (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (b : Bool) :
    e.trans (signChart b) ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff] at he ⊢
  intro e' he'
  obtain ⟨hl, hr⟩ := he e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝓘(ℝ,E)).trans
      ((contDiffGroupoid ∞ 𝓘(ℝ,E)).symm (signChart_mem_groupoid b)) hl
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝓘(ℝ,E)).trans hr (signChart_mem_groupoid b)

def selectedChart (s : M → Bool) (q : M) : OpenPartialHomeomorph M E :=
  (chartAt E q).trans (signChart (s q))

@[simp] theorem selectedChart_source (s : M → Bool) (q : M) :
    (selectedChart (E := E) s q).source = (chartAt E q).source := by
  simp [selectedChart, OpenPartialHomeomorph.trans_source]

theorem selectedChart_mem_maximalAtlas (s : M → Bool) (q : M) :
    selectedChart (E := E) s q ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M :=
  postcompose_mem_maximalAtlas (chartAt E q)
    (IsManifold.chart_mem_maximalAtlas q) (s q)

def signChartedSpace (s : M → Bool) : ChartedSpace E M :=
  Pro002Resume.ChartReselection.selectedCharts (selectedChart (E := E) s)
    (fun q => by simpa using mem_chart_source E q)
    (selectedChart_mem_maximalAtlas s)

theorem signChartedSpace_isManifold (s : M → Bool) :
    letI := signChartedSpace (E := E) s
    IsManifold 𝓘(ℝ,E) ∞ M :=
  Pro002Resume.ChartReselection.selectedCharts_isManifold (selectedChart (E := E) s)
    (fun q => by simpa using mem_chart_source E q)
    (selectedChart_mem_maximalAtlas s)

@[simp] theorem signChartedSpace_chartAt (s : M → Bool) (q : M) :
    letI := signChartedSpace (E := E) s
    chartAt E q = @selectedChart E M _ _ _ cOld s q := rfl

@[simp] theorem selectedChart_apply (s : M → Bool) (q x : M) :
    selectedChart s q x = sign (s q) • chartAt E q x := rfl

@[simp] theorem selectedChart_symm_apply (s : M → Bool) (q : M) (x : E) :
    (selectedChart s q).symm x = (chartAt E q).symm (sign (s q) • x) := rfl

end Pro002Resume.SignChartReselection
