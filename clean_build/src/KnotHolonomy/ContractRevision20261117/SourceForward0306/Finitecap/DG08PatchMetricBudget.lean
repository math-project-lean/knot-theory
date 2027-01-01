import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08FinitePatchIteration

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Metric Filter
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

/-- A nonzero common buffer is chosen only after the finite plateau cover
is selected; no globally uniform chart size is postulated. -/
theorem finitePatch_common_buffer {ι : Type*} (T : Finset ι) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ > 0, ∀ i ∈ T, δ ≤ r i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | insert i T hnot ih =>
    obtain ⟨δ,hδ,hT⟩ := ih
    refine ⟨min (r i) δ,lt_min (hr i) hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (hT _ h)

theorem finitePatch_budget_step (N : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ (N : ℝ) * δ < R := by
  refine ⟨R/((N : ℝ)+1),by positivity,?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ) < (N:ℝ)+1)]
  nlinarith

#print axioms finitePatch_common_buffer
#print axioms finitePatch_budget_step
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
