import AD05_T_1059.ActualMixed
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
/-- Reverses the order of deleting two original positions. -/
def deletePairSwap {n : ℕ} (a : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
 (a.1.succAbove a.2,a.2.predAbove a.1)
theorem deletePairSwap_first {n : ℕ} (a : Fin (n+2) × Fin (n+1)) :
 (deletePairSwap (deletePairSwap a)).1 = a.1 :=
 Fin.succAbove_succAbove_predAbove a.1 a.2
theorem deletePairSwap_ne {n : ℕ} (a : Fin (n+2) × Fin (n+1)) : deletePairSwap a ≠ a := by
 intro h
 exact Fin.succAbove_ne a.1 a.2 (congrArg Prod.fst h)
theorem deletePairSwap_involutive {n : ℕ} (a : Fin (n+2) × Fin (n+1)) :
 deletePairSwap (deletePairSwap a) = a := by
 apply Prod.ext
 · exact deletePairSwap_first a
 · apply (Fin.succAboveOrderEmb a.1).injective
   have h := deletePairSwap_first (deletePairSwap a)
   change (deletePairSwap (deletePairSwap a)).1.succAbove
     (deletePairSwap (deletePairSwap a)).2 = a.1.succAbove a.2 at h
   rw [deletePairSwap_first] at h
   exact h

#print axioms deletePairSwap_first
#print axioms deletePairSwap_ne
#print axioms deletePairSwap_involutive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
