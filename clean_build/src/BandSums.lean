import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import Mathlib.Analysis.Calculus.BumpFunction.Normed
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000

noncomputable section

open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

namespace Knot036.Bands

private theorem sum_range_shift (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) + f n =
      (∑ i ∈ Finset.range n, f (i + 1)) + f 0 :=
  (Finset.sum_range_succ f n).symm.trans (Finset.sum_range_succ' f n)

/-- Absorb the neighboring bands' contribution in the partial sums. -/
theorem summable_by_neighbors (X Y : ℕ → ℝ) (hx : ∀ n, 0 ≤ X n)
    (hb : ∃ B, ∀ n, X n ≤ B) (hy : Summable Y)
    (hr : ∀ i, X (i+1) ≤ Y i + (X i + X (i+1) + X (i+2))/6) : Summable X := by
  obtain ⟨B, hB⟩ := hb
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, X (i+1)
  let C : ℝ := ∑' i, ‖Y i‖
  have hyNorm : Summable (fun i => ‖Y i‖) := summable_norm_iff.mpr hy
  have hY (n : ℕ) : (∑ i ∈ Finset.range n, Y i) ≤ C := calc
    _ ≤ ∑ i ∈ Finset.range n, ‖Y i‖ :=
      Finset.sum_le_sum (fun i _ => by simpa only [Real.norm_eq_abs] using le_abs_self (Y i))
    _ ≤ C := hyNorm.sum_le_tsum (Finset.range n) (fun i _ => norm_nonneg (Y i))
  refine summable_of_sum_range_le (c := 2 * (C + (X 0 + B)/6) + X 0) hx ?_
  intro n
  have hBefore : (∑ i ∈ Finset.range n, X i) ≤ S n + X 0 := by
    change (∑ i ∈ Finset.range n, X i) ≤ (∑ i ∈ Finset.range n, X (i+1)) + X 0
    linarith only [sum_range_shift X n, hx n]
  have hAfter : (∑ i ∈ Finset.range n, X (i+2)) ≤ S n + B := by
    have hs := sum_range_shift (fun i => X (i+1)) n
    change S n + X (n+1) = (∑ i ∈ Finset.range n, X (i+2)) + X 1 at hs
    linarith only [hs, hB (n+1), hx 1]
  have hStep :
      S n ≤ (∑ i ∈ Finset.range n, Y i) +
        ((∑ i ∈ Finset.range n, X i) + S n + (∑ i ∈ Finset.range n, X (i+2)))/6 := calc
    S n ≤ ∑ i ∈ Finset.range n, (Y i + (X i + X (i+1) + X (i+2))/6) :=
      Finset.sum_le_sum (fun i _ => hr i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp only [S, Finset.sum_add_distrib]
  have hAbsorb : S n ≤ 2 * (C + (X 0 + B)/6) := by
    linarith only [hStep, hY n, hBefore, hAfter]
  linarith only [hBefore, hAbsorb]

/-- Each fixed offset in a block gives an injectively indexed subseries. -/
theorem summable_group (Y : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (hy : Summable Y) :
    Summable (fun i : ℕ => ∑ j ∈ Finset.range m, Y (i*m+j)) := by
  have hOffset (j : ℕ) : Summable (fun i : ℕ => Y (i*m+j)) :=
    hy.comp_injective (i := fun i : ℕ => i*m+j) (fun _ _ hij =>
      Nat.mul_right_cancel hm (Nat.add_right_cancel hij))
  have hPartial (k : ℕ) : Summable (fun i : ℕ => ∑ j ∈ Finset.range k, Y (i*m+j)) := by
    induction k with
    | zero =>
        simpa only [Finset.range_zero, Finset.sum_empty] using
          (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    | succ k ih =>
        simpa only [Finset.sum_range_succ, Pi.add_apply] using ih.add (hOffset k)
  exact hPartial m

private theorem sum_range_blocks (f : ℕ → ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range (n*m), f k) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- A summable bound for the coarse blocks bounds all fine partial sums. -/
theorem summable_fine (X Y : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (hx : ∀ n, 0 ≤ X n)
    (hy : Summable Y) (hd : ∀ i j : ℕ, j < m → X (i*m+j) ≤ Y i) : Summable X := by
  have hY (i : ℕ) : 0 ≤ Y i := (hx (i*m+0)).trans (hd i 0 hm)
  have hMul : Summable (fun i => (m : ℝ) * Y i) := hy.mul_left (m : ℝ)
  refine summable_of_sum_range_le (c := ∑' i, (m : ℝ) * Y i) hx ?_
  intro n
  have hn : n ≤ n*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt hm)
  calc
    (∑ k ∈ Finset.range n, X k) ≤ ∑ k ∈ Finset.range (n*m), X k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun k _ _ => hx k)
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, X (i*m+j) :=
      sum_range_blocks X m n
    _ ≤ ∑ i ∈ Finset.range n, (m : ℝ) * Y i := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      calc
        _ ≤ ∑ j ∈ Finset.range m, Y i :=
          Finset.sum_le_sum (fun j hj => hd i j (Finset.mem_range.mp hj))
        _ = _ := by simp [nsmul_eq_mul]
    _ ≤ ∑' i, (m : ℝ) * Y i :=
      hMul.sum_le_tsum (Finset.range n) (fun i _ => mul_nonneg (Nat.cast_nonneg m) (hY i))

theorem summable_neighbor (Y : ℕ → ℝ) (hy : Summable Y) :
    Summable (fun i : ℕ => Y i + Y (i+1) + Y (i+2)) := by
  have hShift (k : ℕ) : Summable (fun i : ℕ => Y (i+k)) :=
    hy.comp_injective (i := fun i : ℕ => i+k) (fun _ _ hij => Nat.add_right_cancel hij)
  exact (hy.add (hShift 1)).add (hShift 2)

#print axioms summable_by_neighbors
#print axioms summable_group
#print axioms summable_fine
#print axioms summable_neighbor

end Knot036.Bands

end
