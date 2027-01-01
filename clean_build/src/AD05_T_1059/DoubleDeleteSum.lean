import AD05_T_1059.DoubleDelete
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
theorem double_delete_sum_zero {M : Type*} [AddCommGroup M] {n : ℕ}
 (G : Fin (n+2) × Fin (n+1) → M) (hG : ∀ a, G a = G (deletePairSwap a)) :
 (∑ i : Fin (n+2), ∑ j : Fin (n+1), ((-1 : ℤ)^i.val) • (((-1 : ℤ)^j.val) • G (i,j))) = 0 := by
 have hh : (∑ a : Fin (n+2) × Fin (n+1), ((-1 : ℤ)^(a.1.val+a.2.val)) • G a) = 0 := by
  apply Finset.sum_involution (fun a _ => deletePairSwap a)
  · intro a ha
    rw [← hG a,← add_smul,deletePair_sign,zero_smul]
  · intro a ha hne
    exact deletePairSwap_ne a
  · intro a ha
    exact Finset.mem_univ _
  · intro a ha
    exact deletePairSwap_involutive a
 simpa only [Fintype.sum_prod_type,pow_add,mul_smul] using hh
#print axioms double_delete_sum_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
