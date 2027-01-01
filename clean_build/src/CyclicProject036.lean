import Mathlib.Analysis.CStarAlgebra.Classes

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace Knot036.Tail

/-- A cyclic average produces a vector in the prescribed eigenspace while
preserving the vector modulo the given submodule. -/
theorem cyclic_project {A : Type*} [AddCommGroup A] [Module ℂ A]
    (T : A →ₗ[ℂ] A) (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z ^ n = 1)
    (ht : ∀ a, (T ^ n) a = a) (a : A) (U : Submodule ℂ A)
    (ha : ∀ j < n, (T ^ j) a - (z ^ j) • a ∈ U) :
    ∃ b : A, T b = z • b ∧ b - a ∈ U := by
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (Nat.ne_of_gt hn)] at hz
    exact zero_ne_one hz
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let term (j : ℕ) : A := z⁻¹ ^ j • (T ^ j) a
  let b : A := (n : ℂ)⁻¹ • (∑ j ∈ Finset.range n, term j)
  have hcycle : term n = term 0 := by
    simp only [term, inv_pow, hz, inv_one, ht, pow_zero, one_smul] <;> rfl
  have hrotate : (∑ j ∈ Finset.range n, term (j + 1)) = ∑ j ∈ Finset.range n, term j := by
    have hshift : (∑ j ∈ Finset.range n, term j) + term n =
        (∑ j ∈ Finset.range n, term (j + 1)) + term 0 :=
      (Finset.sum_range_succ term n).symm.trans (Finset.sum_range_succ' term n)
    rw [hcycle] at hshift
    exact (add_right_cancel hshift).symm
  have hstep (j : ℕ) : T (term j) = z • term (j + 1) := by
    have hpow : (T ^ (j + 1)) a = T ((T ^ j) a) := by
      rw [pow_succ' T j] <;> rfl
    change T (z⁻¹ ^ j • (T ^ j) a) =
      z • (z⁻¹ ^ (j + 1) • (T ^ (j + 1)) a)
    rw [map_smul, hpow, pow_succ' (z⁻¹) j, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  have hsum : T (∑ j ∈ Finset.range n, term j) = z • (∑ j ∈ Finset.range n, term j) := by
    calc
      _ = ∑ j ∈ Finset.range n, z • term (j + 1) := by simp only [map_sum, hstep]
      _ = _ := by rw [← Finset.smul_sum, hrotate]
  refine ⟨b, ?_, ?_⟩
  · simp only [b, map_smul, hsum, smul_smul, mul_comm]
  · have hterm (j : ℕ) (hj : j < n) : term j - a ∈ U := by
      have h := U.smul_mem (z⁻¹ ^ j) (ha j hj)
      have hnormalize : (z⁻¹ ^ j) * z ^ j = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero j hz0)]
      rw [smul_sub, smul_smul, hnormalize, one_smul] at h
      exact h
    have hmem : (∑ j ∈ Finset.range n, (term j - a)) ∈ U :=
      U.sum_mem (fun j hj ↦ hterm j (Finset.mem_range.mp hj))
    simpa only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ n, smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul]
      using U.smul_mem ((n : ℂ)⁻¹) hmem

#print axioms cyclic_project

end Knot036.Tail
