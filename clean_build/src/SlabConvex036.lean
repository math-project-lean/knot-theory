import CorePiece

/-! Log convexity at the two parities controls the slab norms and makes the even
subsequence Cauchy. -/
noncomputable section
namespace Knot036.Tail

open Filter
open scoped BigOperators Topology

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem antitone_of_logConvex_subexponential (b : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ b n)
    (hconv : ∀ n, b (n + 1) ^ 2 ≤ b n * b (n + 2))
    (hgrowth : ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n, b n ≤ C * r ^ n) :
    Antitone b := by
  refine antitone_nat_of_succ_le ?_
  intro n
  by_contra! hincrease
  have hbnext : 0 < b (n + 1) := (hnonneg n).trans_lt hincrease
  have hb : 0 < b n := by
    by_contra! hn
    have hz : b n = 0 := le_antisymm hn (hnonneg n)
    have h := hconv n
    rw [hz, zero_mul] at h
    exact (not_lt_of_ge h) (pow_pos hbnext 2)
  let q : ℝ := b (n + 1) / b n
  have hq : 1 < q := (lt_div_iff₀ hb).2 (by simpa only [one_mul] using hincrease)
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hstep (k : ℕ) : 0 < b (n + k) ∧ q * b (n + k) ≤ b (n + k + 1) := by
    induction k with
    | zero =>
      change 0 < b n ∧ q * b n ≤ b (n + 1)
      exact ⟨hb, (div_mul_cancel₀ _ hb.ne').le⟩
    | succ k hk =>
      change 0 < b (n + k + 1) ∧ q * b (n + k + 1) ≤ b (n + k + 2)
      refine ⟨(mul_pos hqpos hk.1).trans_le hk.2, ?_⟩
      refine le_of_mul_le_mul_right ?_ hk.1
      calc
        q * b (n + k + 1) * b (n + k) =
            (q * b (n + k)) * b (n + k + 1) := by ring
        _ ≤ b (n + k + 1) * b (n + k + 1) :=
          mul_le_mul_of_nonneg_right hk.2 (hnonneg (n + k + 1))
        _ ≤ b (n + k + 2) * b (n + k) := by
          rw [mul_comm (b (n + k + 2)), ← pow_two]
          exact hconv (n + k)
  have hpower (k : ℕ) : b n * q ^ k ≤ b (n + k) := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ]
      calc
        b n * (q ^ k * q) = q * (b n * q ^ k) := by ring
        _ ≤ q * b (n + k) := mul_le_mul_of_nonneg_left hk hqpos.le
        _ ≤ b (n + k + 1) := (hstep k).2
  let r : ℝ := (1 + q) / 2
  have hr : 1 < r := by dsimp [r]; linarith only [hq]
  have hrq : r < q := by dsimp [r]; linarith only [hq]
  have hrpos : 0 < r := zero_lt_one.trans hr
  obtain ⟨C, hC⟩ := hgrowth r hr
  have hratio : 1 < q / r :=
    (lt_div_iff₀ hrpos).2 (by simpa only [one_mul] using hrq)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * r ^ n / b n) hratio
  have hlarge : C * r ^ n < b n * (q / r) ^ k := calc
    C * r ^ n < (q / r) ^ k * b n := (div_lt_iff₀ hb).1 hk
    _ = b n * (q / r) ^ k := mul_comm _ _
  have hupper : b n * (q / r) ^ k ≤ C * r ^ n := calc
    b n * (q / r) ^ k = (b n * q ^ k) / r ^ k := by
      rw [div_pow, mul_div_assoc]
    _ ≤ C * r ^ n := (div_le_iff₀ (pow_pos hrpos k)).2 (by
      simpa only [pow_add, mul_assoc] using (hpower k).trans (hC (n + k)))
  exact (not_lt_of_ge hupper) hlarge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : ℕ → H}
  (heven : ∀ i j : ℕ, inner ℝ (a (2 * i)) (a (2 * j)) = ‖a (i + j)‖ ^ 2)
  (hodd : ∀ i j : ℕ, inner ℝ (a (2 * i + 1)) (a (2 * j + 1)) = ‖a (i + j + 1)‖ ^ 2)
  (hgrowth : ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n, ‖a n‖ ≤ C * r ^ n)

include heven hodd hgrowth

theorem slabNormAntitone : Antitone (fun n : ℕ => ‖a n‖) := by
  refine antitone_of_logConvex_subexponential (fun n => ‖a n‖)
    (fun n => norm_nonneg _) ?_ hgrowth
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := real_inner_le_norm (a (2 * k)) (a (2 * (k + 1)))
    rw [heven k (k + 1)] at h
    simpa only [show k + (k + 1) = 2 * k + 1 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega] using h
  · have h := real_inner_le_norm (a (2 * k + 1)) (a (2 * (k + 1) + 1))
    rw [hodd k (k + 1)] at h
    simpa only [show k + (k + 1) + 1 = (2 * k + 1) + 1 by omega,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using h

theorem slabNormSuccLe (n : ℕ) : ‖a (n + 1)‖ ≤ ‖a n‖ :=
  slabNormAntitone heven hodd hgrowth (Nat.le_succ n)

theorem slabNormLeZero (n : ℕ) : ‖a n‖ ≤ ‖a 0‖ :=
  slabNormAntitone heven hodd hgrowth (Nat.zero_le n)

theorem slabSumNormSqLe (N : ℕ) :
    (∑ k ∈ Finset.range N, ‖a k‖ ^ 2) ≤ (N : ℝ) * ‖a 0‖ ^ 2 := by
  calc
    (∑ k ∈ Finset.range N, ‖a k‖ ^ 2) ≤ ∑ _k ∈ Finset.range N, ‖a 0‖ ^ 2 :=
      Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (slabNormLeZero heven hodd hgrowth k) 2
    _ = (N : ℝ) * ‖a 0‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem slabEvenTendsto [CompleteSpace H] :
    ∃ v : H, Tendsto (fun n : ℕ => a (2 * n)) atTop (𝓝 v) := by
  let f : ℕ → ℝ := fun n => ‖a n‖ ^ 2
  have hf : Antitone f := by
    intro i j hij
    exact pow_le_pow_left₀ (norm_nonneg _) (slabNormAntitone heven hodd hgrowth hij) 2
  have hbounded : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sq_nonneg ‖a n‖
  let L : ℝ := ⨅ n, f n
  have hlimit : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciInf hf hbounded
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 ?_)
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlimit (ε ^ 2 / 2)
    (div_pos (pow_pos hε 2) (by norm_num))
  have hnear (k : ℕ) (hk : N ≤ k) : f k < L + ε ^ 2 / 2 := by
    have h := hN k hk
    rw [Real.dist_eq] at h
    have hsub := (le_abs_self (f k - L)).trans_lt h
    linarith only [hsub]
  refine ⟨N, ?_⟩
  intro i hi j hj
  have hiNear := hnear (2 * i) (by omega)
  have hjNear := hnear (2 * j) (by omega)
  have hmid : L ≤ f (i + j) := ciInf_le hbounded (i + j)
  have hdist :
      dist (a (2 * i)) (a (2 * j)) ^ 2 = f (2 * i) - 2 * f (i + j) + f (2 * j) := by
    simp only [dist_eq_norm, norm_sub_sq_real, heven, f]
  have hsmall : dist (a (2 * i)) (a (2 * j)) ^ 2 < ε ^ 2 := by
    rw [hdist]
    linarith only [hiNear, hjNear, hmid]
  by_contra! hlarge
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hlarge 2)) hsmall

#print axioms slabNormAntitone
#print axioms slabNormSuccLe
#print axioms slabNormLeZero
#print axioms slabSumNormSqLe
#print axioms slabEvenTendsto

end Knot036.Tail
