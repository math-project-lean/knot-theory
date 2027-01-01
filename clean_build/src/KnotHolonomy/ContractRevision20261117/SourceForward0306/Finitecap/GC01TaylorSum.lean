import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01TaylorCongr
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem taylorSeries_finset_sum
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nonempty ι]
    {S : Set E} {n : WithTop ℕ∞}
    {f : ι → E → F} {P : ι → E → FormalMultilinearSeries ℝ E F}
    (hf : ∀ i, HasFTaylorSeriesUpToOn n (f i) (P i) S) (s : Finset ι) :
    HasFTaylorSeriesUpToOn n (∑ i ∈ s, f i) (∑ i ∈ s, P i) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := taylorSeries_const_smul (hf (Classical.choice ‹Nonempty ι›)) 0
    simp only [Finset.sum_empty]
    simp only [zero_smul] at hz
    convert hz using 1 <;> ext <;> rfl
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

#print axioms taylorSeries_finset_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
