import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09CompactSupportedIntegral
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- Native chart integrability is furnished by the compact image of the
actual smooth cutoff support. The coordinate chart target need not be open
in the ambient vector space. -/
theorem chart_weight_integrable {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (e : PartialEquiv X E) (hT : MeasurableSet e.target)
    (he : ContinuousOn e e.source) (hi : ContinuousOn e.symm e.target)
    (w : X → ℝ) (hw : Continuous w) (hK : IsCompact (tsupport w))
    (hS : tsupport w ⊆ e.source) (f : E → ℂ) (hf : ContinuousOn f e.target) :
    IntegrableOn (fun z => w (e.symm z) • f z) e.target μ := by
  have hc : IsCompact (e '' tsupport w) := hK.image_of_continuousOn (he.mono hS)
  have ht : e '' tsupport w ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (hS hp)
  refine integrableOn_of_chart_support μ _ _ hT hc ht _ ((hw.comp_continuousOn hi).smul hf) ?_
  intro z hz hzK
  have heK : e.symm z ∉ tsupport w := by
    intro hs
    exact hzK ⟨e.symm z, hs, e.right_inv hz⟩
  have hzero : w (e.symm z) = 0 := by
    by_contra hn
    exact heK (subset_closure hn)
  rw [hzero,zero_smul]

#print axioms chart_weight_integrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
