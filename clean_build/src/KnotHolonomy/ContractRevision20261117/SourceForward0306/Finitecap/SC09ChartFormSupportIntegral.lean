import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09CompactSupportedIntegral
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

theorem chartForm_weightIntegrable {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (e : PartialEquiv X E) (hT : MeasurableSet e.target)
    (he : ContinuousOn e e.source) (hi : ContinuousOn e.symm e.target)
    (w : X → ℝ) (hw : Continuous w) (K : Set X) (hK : IsCompact K) (hS : K ⊆ e.source)
    (f : E → ℂ) (hf : ContinuousOn f e.target)
    (hZ : ∀ y ∈ e.target, e.symm y ∉ K → f y = 0) :
    IntegrableOn (fun z => w (e.symm z) • f z) e.target μ := by
  have hc : IsCompact (e '' K) := hK.image_of_continuousOn (he.mono hS)
  have ht : e '' K ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (hS hp)
  refine integrableOn_of_chart_support μ _ _ hT hc ht _ ((hw.comp_continuousOn hi).smul hf) ?_
  intro z hz hzK
  have heK : e.symm z ∉ K := by
    intro hs
    exact hzK ⟨e.symm z, hs, e.right_inv hz⟩
  rw [hZ z hz heK,smul_zero]

#print axioms chartForm_weightIntegrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
