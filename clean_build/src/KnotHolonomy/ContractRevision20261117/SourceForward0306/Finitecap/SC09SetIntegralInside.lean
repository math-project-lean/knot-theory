import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

theorem setIntegral_inside_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U S : Set X} (hU : MeasurableSet U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    (f : X → ℂ) :
    (∫ z in S, U.indicator f z ∂μ) = ∫ z in U, f z ∂μ := by
  rw [← integral_indicator hS,← integral_indicator hU]
  congr 1
  funext z
  by_cases hz : z ∈ U
  · rw [indicator_of_mem (hUS hz)]
  · by_cases hs : z ∈ S
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs,indicator_of_notMem hz]

#print axioms setIntegral_inside_indicator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
