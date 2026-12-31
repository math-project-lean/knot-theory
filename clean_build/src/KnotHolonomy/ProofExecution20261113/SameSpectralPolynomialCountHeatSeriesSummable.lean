import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Card

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameSpectralPolynomialCountHeatSeriesSummable

universe u

open Set Filter Function
open scoped BigOperators _root_.Topology

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B483:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "GAUSSIAN_MAJORANT_START"

private theorem summable_polynomial_gaussian_majorant (C t : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (k : ℕ) :
    Summable (fun n : ℕ => C * ((n : ℝ) + 2) ^ k * Real.exp (-t * (n : ℝ) ^ 2)) := by
  have hShift : Summable (fun n : ℕ =>
      ((n : ℝ) + 2) ^ k * Real.exp (-t * ((n : ℝ) + 2))) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (Real.summable_pow_mul_exp_neg_nat_mul k ht).comp_injective
        (add_left_injective (2 : ℕ))
  refine (hShift.mul_left (C * Real.exp (t * 2))).of_nonneg_of_le ?_ ?_
  · intro n
    have hBase : 0 ≤ (n : ℝ) + 2 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hBase _)) (Real.exp_nonneg _)
  · intro n
    have hBase : 0 ≤ (n : ℝ) + 2 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hSquare : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact_mod_cast Nat.le_mul_self n
    have hExp : Real.exp (-t * (n : ℝ) ^ 2) ≤
        Real.exp (t * 2) * Real.exp (-t * ((n : ℝ) + 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        -t * (n : ℝ) ^ 2 ≤ -t * (n : ℝ) :=
          mul_le_mul_of_nonpos_left hSquare (neg_nonpos.mpr ht.le)
        _ = t * 2 + -t * ((n : ℝ) + 2) := by ring
    calc
      C * ((n : ℝ) + 2) ^ k * Real.exp (-t * (n : ℝ) ^ 2) ≤
          C * ((n : ℝ) + 2) ^ k *
            (Real.exp (t * 2) * Real.exp (-t * ((n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hExp (mul_nonneg hC (pow_nonneg hBase _))
      _ = (C * Real.exp (t * 2)) *
          (((n : ℝ) + 2) ^ k * Real.exp (-t * ((n : ℝ) + 2))) := by ring

run_cmd recordBoundary "GAUSSIAN_MAJORANT_END"
run_cmd recordBoundary "PUBLIC_SPECTRAL_WEIGHT_SUMMABILITY_START"

theorem original_polynomial_spectral_count_gives_all_heat_weights_summable :
    ∀ (I : Type u) (ev : I → ℝ) (C : ℝ), 0 ≤ C →
      (∀ N : ℕ, Set.Finite {i : I | |ev i| ≤ (N : ℝ)} ∧
        ((Set.ncard {i : I | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
      ∀ (t : ℝ), 0 < t → ∀ r : ℕ,
        Summable (fun i : I => (1 + |ev i|) ^ r * Real.exp (-t * (ev i) ^ 2)) := by
  classical
  intro I ev C hC hCount t ht r
  let weight : I → ℝ := fun i => (1 + |ev i|) ^ r * Real.exp (-t * (ev i) ^ 2)
  let shell : ℕ → Set I := fun n => {i | Nat.floor |ev i| = n}
  have hWeight : ∀ i, 0 ≤ weight i := by
    intro i
    exact mul_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _) (Real.exp_nonneg _)
  have hUpper (n : ℕ) {i : I} (hi : i ∈ shell n) : |ev i| < (n : ℝ) + 1 := by
    change Nat.floor |ev i| = n at hi
    simpa only [hi] using Nat.lt_floor_add_one |ev i|
  have hSubset (n : ℕ) : shell n ⊆ {i : I | |ev i| ≤ ((n + 1 : ℕ) : ℝ)} := by
    intro i hi
    change |ev i| ≤ ((n + 1 : ℕ) : ℝ)
    simpa only [Nat.cast_add, Nat.cast_one] using (hUpper n hi).le
  have hFinite (n : ℕ) : (shell n).Finite :=
    (hCount (n + 1)).1.subset (hSubset n)
  have hCard (n : ℕ) : ((shell n).ncard : ℝ) ≤ C * ((n : ℝ) + 2) ^ 4 := by
    calc
      ((shell n).ncard : ℝ) ≤ (Set.ncard {i : I | |ev i| ≤ ((n + 1 : ℕ) : ℝ)} : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (hSubset n) (hCount (n + 1)).1
      _ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ 4 := (hCount (n + 1)).2
      _ = C * ((n : ℝ) + 2) ^ 4 := by rw [Nat.cast_add, Nat.cast_one]; ring
  have hInShell (n : ℕ) (i : shell n) :
      weight i ≤ ((n : ℝ) + 2) ^ r * Real.exp (-t * (n : ℝ) ^ 2) := by
    have hFloor : Nat.floor |ev (i : I)| = n := i.property
    have hLower : (n : ℝ) ≤ |ev (i : I)| := by
      simpa only [hFloor] using Nat.floor_le (abs_nonneg (ev (i : I)))
    have hBase : 1 + |ev (i : I)| ≤ (n : ℝ) + 2 := by
      linarith [hUpper n i.property]
    have hSquare : (n : ℝ) ^ 2 ≤ (ev (i : I)) ^ 2 := by
      rw [← sq_abs (ev (i : I))]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLower 2
    have hExp : Real.exp (-t * (ev (i : I)) ^ 2) ≤ Real.exp (-t * (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSquare (neg_nonpos.mpr ht.le))
    exact mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (abs_nonneg _)) hBase r)
      hExp (Real.exp_nonneg _) (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
  have hUnique : ∀ i, ∃! n, i ∈ shell n :=
    fun i => ⟨Nat.floor |ev i|, rfl, fun n hn => (show Nat.floor |ev i| = n from hn).symm⟩
  change Summable weight
  refine (summable_partition hWeight hUnique).mpr ⟨?_, ?_⟩
  · intro n
    let : Fintype (shell n) := (hFinite n).fintype
    exact Summable.of_finite
  · refine (summable_polynomial_gaussian_majorant C t hC ht (r + 4)).of_nonneg_of_le ?_ ?_
    · intro n
      exact tsum_nonneg fun i : shell n => hWeight i
    · intro n
      let : Fintype (shell n) := (hFinite n).fintype
      let cap : ℝ := ((n : ℝ) + 2) ^ r * Real.exp (-t * (n : ℝ) ^ 2)
      have hCap : 0 ≤ cap :=
        mul_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) _) (Real.exp_nonneg _)
      calc
        (∑' i : shell n, weight i) = ∑ i : shell n, weight i := tsum_fintype _
        _ ≤ ∑ _ : shell n, cap := Finset.sum_le_sum fun i _ => hInShell n i
        _ = ((shell n).ncard : ℝ) * cap := by
          rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, nsmul_eq_mul]
        _ ≤ (C * ((n : ℝ) + 2) ^ 4) * cap := mul_le_mul_of_nonneg_right (hCard n) hCap
        _ = C * ((n : ℝ) + 2) ^ (r + 4) * Real.exp (-t * (n : ℝ) ^ 2) := by
          dsimp only [cap]
          rw [pow_add]
          ring

run_cmd recordBoundary "PUBLIC_SPECTRAL_WEIGHT_SUMMABILITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameSpectralPolynomialCountHeatSeriesSummable
