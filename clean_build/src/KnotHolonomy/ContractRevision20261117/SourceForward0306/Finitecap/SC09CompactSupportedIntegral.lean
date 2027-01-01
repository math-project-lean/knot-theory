import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- Measurable extension is used only to compare integrals. The hypothesis
is continuity on the native sampling domain, not smoothness across the seam. -/
theorem integrableOn_of_chart_support {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (U K : Set X) (hU : MeasurableSet U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X → ℂ) (hf : ContinuousOn f U) (hz : ∀ x ∈ U, x ∉ K → f x = 0) :
    IntegrableOn f U μ := by
  have hk : IntegrableOn f K μ := (hf.mono hKU).integrableOn_compact hK
  have he : U.indicator f = K.indicator f := by
    funext x
    by_cases h : x ∈ K
    · rw [indicator_of_mem (hKU h),indicator_of_mem h]
    · rw [indicator_of_notMem h]
      by_cases hu : x ∈ U
      · rw [indicator_of_mem hu, hz x hu h]
      · exact indicator_of_notMem hu f
  rw [← integrable_indicator_iff hU,he,integrable_indicator_iff hK.measurableSet]
  exact hk

#print axioms integrableOn_of_chart_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
