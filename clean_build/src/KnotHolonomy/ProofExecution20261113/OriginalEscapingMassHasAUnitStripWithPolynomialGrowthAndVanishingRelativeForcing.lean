import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped _root_.Topology BigOperators Classical
set_option maxHeartbeats 790000000
set_option maxRecDepth 128000
set_option synthInstance.maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalEscapingMassHasAUnitStripWithPolynomialGrowthAndVanishingRelativeForcing

private theorem find_band (a : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ n, Antitone (a n))
    (hb : ∀ R, ∃ C : ℝ, ∀ n, a n 0 - a n R ≤ C)
    (he : ∀ R N : ℕ, ∃ n ≥ N, δ ≤ a n R)
    (b h N : ℕ) :
    ∃ n ≥ N, ∃ r ≥ b, δ ≤ a n (r + h) ∧ a n r ≤ 2 * a n (r + h) := by
  obtain ⟨C, hC⟩ := hb (b + h)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  have hk' := (div_lt_iff₀ hδ).mp hk
  let x (j : ℕ) := b + j * h
  have hx (j : ℕ) : x (j + 1) = x j + h := by simp [x, Nat.succ_mul, Nat.add_assoc]
  obtain ⟨n, hn, hn'⟩ := he (x (k + 1)) N
  refine ⟨n, hn, ?_⟩
  by_contra bad
  have step (j : ℕ) (hj : j ≤ k) : 2 * a n (x (j + 1)) < a n (x j) := by
    have hj' : x (j + 1) ≤ x (k + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right h (Nat.succ_le_succ hj)) b
    have hlow := hn'.trans (ha n hj')
    rw [hx] at hlow ⊢
    exact lt_of_not_ge fun hle => bad ⟨x j, Nat.le_add_right _ _, hlow, hle⟩
  have first : a n (x 1) < C := by
    have h0 := step 0 (Nat.zero_le _)
    have hu := (ha n (show 0 ≤ x 0 from Nat.zero_le _))
    have hc := hC n
    rw [show b + h = x 1 by simp [x]] at hc
    linarith only [h0, hu, hc]
  have chain (j : ℕ) (hj : j ≤ k) :
      a n (x (j + 1)) + (j : ℝ) * δ ≤ a n (x 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hm : x (j + 1 + 1) ≤ x (k + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right h (Nat.succ_le_succ hj)) b
      rw [Nat.cast_succ]
      linarith only [ih (by omega), step (j+1) hj, hn'.trans (ha n hm)]
  linarith only [chain k le_rfl, first, hn', hδ, hk']

private theorem telescope (F : ℕ → ℝ) (s J : ℕ) :
    (∑ j ∈ Finset.range J, (F (s+j) - F (s+j+1))) = F s - F (s+J) := by
  simpa only [Nat.add_zero, Nat.add_assoc] using
    Finset.sum_range_sub' (fun j => F (s+j)) J

private theorem window_sum (F : ℕ → ℝ) (hm : Antitone F) (hp : ∀ j, 0 ≤ F j)
    (r s l J : ℕ) (hr : r + l ≤ s) :
    (∑ j ∈ Finset.range J, (F (s+j-l) - F (s+j+l+1))) ≤
      (2*(l : ℝ)+1) * F r := by
  calc
    _ = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2*l+1),
          (F (s-l+k+j) - F (s-l+k+j+1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show s+j+l+1 = s+j-l+(2*l+1) by omega]
      rw [← telescope]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show s+j-l+k = s-l+k+j by omega]
    _ ≤ ∑ _k ∈ Finset.range (2*l+1), F r := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [telescope]
      exact (sub_le_self _ (hp _)).trans (hm (by omega))
    _ = _ := by simp [nsmul_eq_mul]

private def factor (l : ℕ) : ℝ := 8 * ((l : ℝ)+1) * ((l : ℝ)+2) * (2*(l : ℝ)+1)

private theorem factor_pos (l : ℕ) : 0 < factor l := by
  unfold factor
  positivity

private theorem weighted_sum (A : ℕ → ℝ) (hm : Antitone A) (hp : ∀ j, 0 ≤ A j)
    (r s i J : ℕ) (hr : r + i ≤ s) :
    (∑ j ∈ Finset.range J, ∑ l ∈ Finset.range (i+1),
      (A (s+j-l) - A (s+j+l+1)) / factor l) ≤ A r / 8 := by
  let u (l : ℕ) := A r / (8 * ((l : ℝ)+1))
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ l ∈ Finset.range (i+1), (u l - u (l+1)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hli := Finset.mem_range.mp hl
      rw [← Finset.sum_div]
      refine (div_le_div_of_nonneg_right (window_sum A hm hp r s l J (by omega))
        (factor_pos l).le).trans ?_
      apply le_of_eq
      unfold u factor
      rw [Nat.cast_succ, show (l : ℝ) + 1 + 1 = (l : ℝ) + 2 by ring]
      field_simp
      ring
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      have h : 0 ≤ u (i+1) := by
        unfold u
        exact div_nonneg (hp _) (by positivity)
      simpa [u] using sub_le_self (u 0) h

private def good (A D : ℕ → ℝ) (i m : ℕ) : Prop :=
  let M := A m - A (m+1)
  0 < M ∧ ((i : ℝ)+1) * (D (m-i) - D (m+i+1)) < M ∧
    ∀ l : ℕ, l ≤ i → A (m-l) - A (m+l+1) ≤ factor l * M

private theorem bad_cost (A D : ℕ → ℝ) (ha : Antitone A) (hd : Antitone D)
    (i m : ℕ) (bad : ¬ good A D i m) :
    A m - A (m+1) ≤ ((i : ℝ)+1) * (D (m-i) - D (m+i+1)) +
      ∑ l ∈ Finset.range (i+1), (A (m-l) - A (m+l+1)) / factor l := by
  let f (l : ℕ) := (A (m-l) - A (m+l+1)) / factor l
  have hp (l : ℕ) : 0 ≤ f l :=
    div_nonneg (sub_nonneg.mpr (ha (by omega))) (factor_pos l).le
  have hd' : 0 ≤ ((i : ℝ)+1) * (D (m-i) - D (m+i+1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hd (by omega)))
  have hs : 0 ≤ ∑ l ∈ Finset.range (i+1), f l := Finset.sum_nonneg fun l _ => hp l
  by_contra h
  have hlt := lt_of_not_ge h
  apply bad
  refine ⟨lt_of_le_of_lt (add_nonneg hd' hs) hlt,
    lt_of_le_of_lt (le_add_of_nonneg_right hs) hlt, ?_⟩
  intro l hl
  have hl' : f l ≤ ∑ k ∈ Finset.range (i+1), f k :=
    Finset.single_le_sum (f := f) (fun k _ => hp k) (Finset.mem_range.mpr (by omega))
  have hlt' : f l < A m - A (m+1) :=
    lt_of_le_of_lt (hl'.trans (le_add_of_nonneg_left hd')) hlt
  rw [mul_comm (factor l)]
  exact ((div_lt_iff₀ (factor_pos l)).mp hlt').le

private theorem choose_site (A D : ℕ → ℝ)
    (ha : Antitone A ∧ (∀ j, 0 ≤ A j) ∧ Tendsto A atTop (𝓝 0))
    (hd : Antitone D ∧ (∀ j, 0 ≤ D j))
    (r s i : ℕ) (hr : r + i ≤ s) (hs : 0 < A s) (hb : A r ≤ 2 * A s)
    (he : ((i : ℝ)+1) * ((2*(i : ℝ)+1) * D r) < A s / 8) :
    ∃ m ≥ s, good A D i m := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((tendsto_order.1 ha.2.2).2 _ (show 0 < A s / 4 by positivity))
  have ht : A (s+J) < A s / 4 := hJ _ (by omega)
  by_contra h
  have hu : A s - A (s+J) ≤
      ((i : ℝ)+1) * ((2*(i : ℝ)+1) * D r) + A r / 8 := by
    rw [← telescope A s J]
    have bad (j : ℕ) : ¬ good A D i (s+j) := fun hg => h ⟨s+j, by omega, hg⟩
    refine (Finset.sum_le_sum (s := Finset.range J)
      (fun j _ => bad_cost A D ha.1 hd.1 i (s+j) (bad j))).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (window_sum D hd.1 hd.2 r s i J hr) (by positivity))
      (weighted_sum A ha.1 ha.2.1 r s i J hr)
  linarith only [hu, ht, hs, hb, he]

private theorem arbitrary_site (a d : ℕ → ℕ → ℝ)
    (ha : ∀ n, Antitone (a n) ∧ (∀ m, 0 ≤ a n m) ∧ Tendsto (a n) atTop (𝓝 0))
    (hd : ∀ n, Antitone (d n) ∧ (∀ m, 0 ≤ d n m))
    (hb : ∀ R, ∃ C : ℝ, ∀ n, a n 0 - a n R ≤ C)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ n, d n R < ε)
    (δ : ℝ) (hδ : 0 < δ) (he : ∀ R N : ℕ, ∃ n ≥ N, δ ≤ a n R)
    (i N : ℕ) :
    ∃ p : ℕ × ℕ, N ≤ p.1 ∧ N ≤ p.2 ∧ 2*i + 2 ≤ p.2 ∧ good (a p.1) (d p.1) i p.2 := by
  let c := 8 * ((i : ℝ)+1) * (2*(i : ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨R, hR⟩ := hu (δ / c) (div_pos hδ hc)
  obtain ⟨n, hn, r, hr, hlow, hdouble⟩ :=
    find_band a δ hδ (fun n => (ha n).1) hb he (R + N + 2*i + 2) (i+1) N
  have hd' : d n r * c < δ :=
    (lt_div_iff₀ hc).mp (lt_of_le_of_lt ((hd n).1 (show R ≤ r by omega)) (hR n))
  have hcost : ((i : ℝ)+1) * ((2*(i : ℝ)+1) * d n r) < a n (r+(i+1)) / 8 := by
    unfold c at hd'
    linarith only [hd', hlow]
  obtain ⟨m, hm, hg⟩ := choose_site (a n) (d n) (ha n) (hd n) r (r+(i+1)) i
    (by omega) (hδ.trans_le hlow) hdouble hcost
  exact ⟨(n,m), hn, show N ≤ m by omega, show 2*i+2 ≤ m by omega, hg⟩

theorem escape_and_local_boundedness_select_a_single_strip_with_all_neighboring_scales_and_vanishing_relative_error :
  ∀ (a d : ℕ → ℕ → ℝ),
    (∀ n, Antitone (a n) ∧ (∀ m, 0 ≤ a n m) ∧ Tendsto (a n) atTop (𝓝 0)) →
    (∀ n, Antitone (d n) ∧ (∀ m, 0 ≤ d n m)) →
    (∀ R, ∃ C : ℝ, ∀ n, a n 0 - a n R ≤ C) →
    (∀ ε : ℝ, 0 < ε → ∃ R, ∀ n, d n R < ε) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ R N : ℕ, ∃ n ≥ N, δ ≤ a n R) →
    ∃ σ t : ℕ → ℕ, StrictMono σ ∧ StrictMono t ∧
      ∀ i, 2*i + 2 ≤ t i ∧
        let A := a (σ i)
        let D := d (σ i)
        let M := A (t i) - A (t i + 1)
        0 < M ∧
        ((i : ℝ) + 1) * (D (t i - i) - D (t i + i + 1)) < M ∧
        ∀ l : ℕ, l ≤ i →
          A (t i - l) - A (t i + l + 1) ≤
            8 * ((l : ℝ) + 1) * ((l : ℝ) + 2) * (2*(l : ℝ) + 1) * M := by
  intro a d ha hd hb hu he
  obtain ⟨δ, hδ, he'⟩ := he
  choose f hf using arbitrary_site a d ha hd hb hu δ hδ he'
  let next (p : ℕ × ℕ) := p.1 + p.2 + 1
  let seq : ℕ → ℕ × ℕ := Nat.rec (f 0 0) (fun j p => f (j+1) (next p))
  have hs (j : ℕ) : seq (j+1) = f (j+1) (next (seq j)) := rfl
  refine ⟨fun j => (seq j).1, fun j => (seq j).2,
    strictMono_nat_of_lt_succ ?_, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro j
    change (seq j).1 < (seq (j+1)).1
    rw [hs]
    exact lt_of_lt_of_le (by unfold next; omega : (seq j).1 < next (seq j))
      (hf (j+1) (next (seq j))).1
  · intro j
    change (seq j).2 < (seq (j+1)).2
    rw [hs]
    exact lt_of_lt_of_le (by unfold next; omega : (seq j).2 < next (seq j))
      (hf (j+1) (next (seq j))).2.1
  · intro j
    change 2*j+2 ≤ (seq j).2 ∧ good (a (seq j).1) (d (seq j).1) j (seq j).2
    cases j with
    | zero => exact (hf 0 0).2.2
    | succ j => exact (hf (j+1) (next (seq j))).2.2

end KnotHolonomy.ProofExecution20261113.OriginalEscapingMassHasAUnitStripWithPolynomialGrowthAndVanishingRelativeForcing
