import P046FourierWeights
import P046CutoffHighpass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace P046.FiniteBudget
open FourierWeights

/-- The exact original finite coefficient/cutoff budget, chosen separately
for each signed order; no all-orders constant is required. -/
def coefficientJetBudget (d : ℕ) (s : ℤ) : ℕ :=
  max (2 * jetHalfOrder d s + 2) (s.natAbs + 2)

theorem symbol_derivatives_within_budget (d : ℕ) (s : ℤ) :
    2 * jetHalfOrder d s ≤ coefficientJetBudget d s := by
  unfold coefficientJetBudget
  omega

theorem inverse_and_remainder_derivatives_within_budget (d : ℕ) (s : ℤ) :
    2 * jetHalfOrder d s + 2 ≤ coefficientJetBudget d s := le_max_left _ _

theorem original_signed_order_within_budget (d : ℕ) (s : ℤ) :
    s.natAbs + 2 ≤ coefficientJetBudget d s := le_max_right _ _

theorem transpose_uses_same_symbol_budget (d : ℕ) (s : ℤ) :
    2 * jetHalfOrder d (-s-1) = 2 * jetHalfOrder d s := by
  rw [SymbolOperator.opposite_jet_budget]

theorem every_requested_original_order (d k : ℕ) (hk : 1 ≤ k)
    (s : ℤ) (hs : 1 - (k : ℤ) ≤ s ∧ s ≤ (k : ℤ) + 2) :
    2 * jetHalfOrder d s + 2 ≤ coefficientJetBudget d s ∧
      s.natAbs + 2 ≤ coefficientJetBudget d s ∧
      decayOrder d s < -(d : ℤ) :=
  ⟨inverse_and_remainder_derivatives_within_budget d s,
    original_signed_order_within_budget d s,decayOrder_lt_neg_dimension d s⟩

end P046.FiniteBudget
