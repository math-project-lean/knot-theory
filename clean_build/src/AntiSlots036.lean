import PairBound036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

namespace Knot036.Tail

open KnotHolonomy.FullContracts20261013.ASDGeometry
open scoped BigOperators InnerProductSpace

theorem anti_slots (a : Fin 6 → ℂ) (ha : qSix a a = -(∑ k, ‖a k‖ ^ 2)) :
    ∀ k, a (complementaryPair k) = (-1 : ℝ) • a k := by
  have hComplement : (∑ k, ‖a (complementaryPair k)‖ ^ 2) = ∑ k, ‖a k‖ ^ 2 := by
    norm_num [Fin.sum_univ_succ, complementaryPair] <;> ring
  have hSum : (∑ k, ‖a k + a (complementaryPair k)‖ ^ 2) = 0 := by
    calc
      _ = 2 * (qSix a a + ∑ k, ‖a k‖ ^ 2) := by
        unfold qSix
        simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum,
          hComplement] <;> ring
      _ = 0 := by rw [ha, neg_add_cancel, mul_zero]
  intro k
  have hk : ‖a k + a (complementaryPair k)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hSum k (Finset.mem_univ k)
  have hz : a k + a (complementaryPair k) = 0 := norm_eq_zero.mp
    (by simpa only [pow_two, mul_eq_zero, or_self] using hk)
  apply eq_of_sub_eq_zero
  rw [neg_one_smul, sub_neg_eq_add, add_comm]
  exact hz

#print axioms anti_slots

end Knot036.Tail
end
