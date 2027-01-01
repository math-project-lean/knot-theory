import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ChartLinearTrace
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- The same finite partition sums the transferred chart integrals back
to the unweighted chart term, with no uniform convergence hypothesis. -/
theorem finiteIntegral_recombine {E : Type*} [MeasurableSpace E]
    {ι : Type*} [Fintype ι] (μ : Measure E) (U : Set E) (hU : MeasurableSet U)
    (w : ι → E → ℝ) (f : E → ℂ)
    (hI : ∀ i, IntegrableOn (fun z => w i z • f z) U μ)
    (hw : ∀ z ∈ U, f z ≠ 0 → ∑ i,w i z = 1) :
    (∑ i, ∫ z in U, w i z • f z ∂μ) = ∫ z in U, f z ∂μ := by
  classical
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  apply setIntegral_congr_fun hU
  intro z hz
  change (∑ i, w i z • f z) = f z
  by_cases h : f z = 0
  · simp [h]
  · rw [← Finset.sum_smul, hw z hz h,one_smul]

#print axioms finiteIntegral_recombine
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
