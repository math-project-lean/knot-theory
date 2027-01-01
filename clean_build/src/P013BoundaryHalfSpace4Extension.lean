import P013BoundaryHalfSpace4JetSeries
import P013BoundaryHalfSpace4Localization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P013HalfSpace4

/-- One smooth ambient extension on one open neighbourhood of a halfspace point.
The function agrees with the given function throughout the retained halfspace. -/
theorem exists_local_smooth_extension_on_halfSpace (f : E → E) (V : Set E)
    (hV : IsOpen V) (z : E) (hz : z ∈ V ∩ H)
    (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ (U : Set E) (F : E → E),
      IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧ ContDiff ℝ ∞ F ∧ EqOn F f (U ∩ H) := by
  obtain ⟨f₀,hf₀,_,hc,U,hU,hzU,hUV,heq⟩ :=
    exists_compact_halfspace_localization f V hV z hz hf
  obtain ⟨F,hF,hFF⟩ := exists_global_smooth_extension_on_halfSpace f₀ hf₀ hc
  refine ⟨U,F,hU,hzU,hUV,hF,?_⟩
  intro y hy
  exact (hFF hy.2).trans (heq hy)

theorem H_eq_positiveHalf4 : H = GC01.positiveHalf4 := by
  ext z
  rw [mem_H]
  rfl

theorem exists_local_smooth_extension_on_positiveHalf4 (f : E → E) (V : Set E)
    (hV : IsOpen V) (z : E) (hz : z ∈ V ∩ GC01.positiveHalf4)
    (hf : ContDiffOn ℝ ∞ f (V ∩ GC01.positiveHalf4)) :
    ∃ (U : Set E) (F : E → E),
      IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧ ContDiff ℝ ∞ F ∧ EqOn F f (U ∩ GC01.positiveHalf4) := by
  rw [← H_eq_positiveHalf4] at hz hf ⊢
  exact exists_local_smooth_extension_on_halfSpace f V hV z hz hf

end P013HalfSpace4

namespace GC01

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  {B : Set M} {γ : M × ℝ → M} {p : M}

/-- The actual `K.chart` admits a possibly different ambient smooth extension.
The original chosen chart, time, domain and flow remain fixed. -/
theorem LocalBoundaryFlowChart.ambient_chart_extension
    (K : LocalBoundaryFlowChart B γ p) (z : EuclideanSpace ℝ (Fin 4))
    (hz : z ∈ K.chart.source ∩ positiveHalf4) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 4))) (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsOpen U ∧ z ∈ U ∧ U ⊆ K.chart.source ∧ ContDiff ℝ ∞ F ∧
      EqOn F K.chart (U ∩ positiveHalf4) :=
  P013HalfSpace4.exists_local_smooth_extension_on_positiveHalf4
    K.chart K.chart.source K.chart.open_source z hz K.smooth

/-- The inverse of the same actual `K.chart` also has an ambient smooth extension. -/
theorem LocalBoundaryFlowChart.ambient_inverse_extension
    (K : LocalBoundaryFlowChart B γ p) (z : EuclideanSpace ℝ (Fin 4))
    (hz : z ∈ K.chart.target ∩ positiveHalf4) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 4))) (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsOpen U ∧ z ∈ U ∧ U ⊆ K.chart.target ∧ ContDiff ℝ ∞ F ∧
      EqOn F K.chart.symm (U ∩ positiveHalf4) :=
  P013HalfSpace4.exists_local_smooth_extension_on_positiveHalf4
    K.chart.symm K.chart.target K.chart.open_target z hz K.inverse_smooth

#print axioms LocalBoundaryFlowChart.ambient_chart_extension
#print axioms LocalBoundaryFlowChart.ambient_inverse_extension
end GC01
end KnotHolonomy.ContractRevision20261117.SourceForward0306
