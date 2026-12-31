import KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace Classical ENNReal
open KnotHolonomy.ProofExecution20261113
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
open private compare_local_mass weight_integrable weight_nonnegative square_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalFiveTailsPayForTheTwoActualResidualWindowsAtEverySingleDrop

universe u

section OneEnd

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}

private def tailSet (X : Type u) (j : ℕ) : Set (ℝ × X) :=
  {p | (j : ℝ) - 2 ≤ p.1}

private def windowSet (X : Type u) (j : ℕ) : Set (ℝ × X) :=
  {p | |p.1 - (j : ℝ)| ≤ 2}

private theorem measurable_tail (j : ℕ) :
    MeasurableSet (tailSet X j) :=
  measurableSet_le measurable_const measurable_fst

omit [MeasurableSpace X] in
private theorem tail_inclusion {j k : ℕ} (h : j ≤ k) :
    tailSet X k ⊆ tailSet X j := by
  intro p hp
  have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
  exact le_trans (sub_le_sub_right hcast 2) hp

/- The second tail starts at j+3. The one-unit gap at the right
edge of the closed window avoids any condition on atoms. -/
omit [MeasurableSpace X] in
private theorem window_inclusion (j : ℕ) :
    windowSet X j ⊆ tailSet X j \ tailSet X (j + 5) := by
  intro p hp
  change |p.1 - (j : ℝ)| ≤ 2 at hp
  obtain ⟨hleft, hright⟩ := abs_le.mp hp
  constructor
  · change (j : ℝ) - 2 ≤ p.1
    linarith only [hleft]
  · change ¬ ((↑(j + 5 : ℕ) : ℝ) - 2 ≤ p.1)
    push_cast
    linarith only [hright]

private def tail (r : Lp F₄ 2 ν) (j : ℕ) : ℝ :=
  ∫ p in tailSet X j, ‖r p‖ ^ 2 ∂ν

private def window (r : Lp F₄ 2 ν) (j : ℕ) : ℝ :=
  ∫ p in windowSet X j, ‖r p‖ ^ 2 ∂ν

private theorem mass_mono (r : Lp F₄ 2 ν) {s t : Set (ℝ × X)}
    (hst : s ⊆ t) :
    (∫ p in s, ‖r p‖ ^ 2 ∂ν) ≤ ∫ p in t, ‖r p‖ ^ 2 ∂ν := by
  apply setIntegral_mono_set (square_integrable r).integrableOn
  · exact Eventually.of_forall fun _ => sq_nonneg _
  · exact Eventually.of_forall fun _ hp => hst hp

private theorem tail_nonneg (r : Lp F₄ 2 ν) (j : ℕ) :
    0 ≤ tail r j :=
  integral_nonneg fun _ => sq_nonneg _

private theorem tail_antitone (r : Lp F₄ 2 ν) :
    Antitone (tail r) := by
  intro j k h
  exact mass_mono r (tail_inclusion h)

private theorem window_drop (r : Lp F₄ 2 ν) (j : ℕ) :
    0 ≤ window r j ∧ window r j ≤ tail r j - tail r (j + 5) := by
  constructor
  · exact integral_nonneg fun _ => sq_nonneg _
  · calc
      window r j ≤
          ∫ p in tailSet X j \ tailSet X (j + 5), ‖r p‖ ^ 2 ∂ν :=
        mass_mono r (window_inclusion j)
      _ = tail r j - tail r (j + 5) :=
        setIntegral_sdiff (measurable_tail (j + 5))
          (square_integrable r).integrableOn
          (tail_inclusion (Nat.le_add_right j 5))

/- Use the same lower multiplier for every shift and both ends.
In particular we never multiply a tail inequality by a possibly
negative number when the center precedes the common reference. -/
private theorem shifted_weight_bound
    {a b A E : ℝ} (r : Lp F₄ 2 ν)
    (ha : a ≤ A)
    (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (hw : (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E)
    (j i : ℕ) :
    ((j : ℝ) - A - 1) * tail r (j + i) ≤ 25 * E := by
  have hlow : ∀ p ∈ tailSet X (j + i),
      (j : ℝ) - A - 1 ≤ 1 + p.1 - a := by
    intro p hp
    have htime : (j : ℝ) - 2 ≤ p.1 :=
      tail_inclusion (Nat.le_add_right j i) hp
    linarith only [htime, ha]
  exact le_trans (compare_local_mass r _ (measurable_tail (j + i))
    ((j : ℝ) - A - 1) hlow (weight_integrable ht r)
    (weight_nonnegative ht r)) hw

end OneEnd

section Sums

private def five (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 5, D (j + i)

private theorem five_nonneg {D : ℕ → ℝ}
    (h : ∀ j, 0 ≤ D j) (j : ℕ) :
    0 ≤ five D j :=
  Finset.sum_nonneg fun i _ => h (j + i)

private theorem five_antitone {D : ℕ → ℝ}
    (h : Antitone D) :
    Antitone (five D) := by
  intro j k hjk
  exact Finset.sum_le_sum fun i _ => h (Nat.add_le_add_right hjk i)

private theorem five_weight {D : ℕ → ℝ} {A E : ℝ}
    (h : ∀ j i : ℕ, ((j : ℝ) - A - 1) * D (j + i) ≤ 25 * E)
    (j : ℕ) :
    ((j : ℝ) - A - 1) * five D j ≤ 125 * E := by
  unfold five
  rw [Finset.mul_sum]
  calc
    (∑ i ∈ Finset.range 5, ((j : ℝ) - A - 1) * D (j + i)) ≤
        ∑ _i ∈ Finset.range 5, 25 * E :=
      Finset.sum_le_sum fun i _ => h j i
    _ = 125 * E := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

private theorem five_drop (D : ℕ → ℝ) (j : ℕ) :
    five D j - five D (j + 1) = D j - D (j + 5) := by
  unfold five
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i ∈ Finset.range 5, (D (j + i) - D (j + 1 + i))) =
        ∑ i ∈ Finset.range 5, (D (j + i) - D (j + (i + 1))) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    _ = D j - D (j + 5) := by
      exact Finset.sum_range_sub' (fun i => D (j + i)) 5

private def both (D : Bool → ℕ → ℝ) (j : ℕ) : ℝ :=
  five (D false) j + five (D true) j

private theorem both_nonneg {D : Bool → ℕ → ℝ}
    (h : ∀ e j, 0 ≤ D e j) (j : ℕ) :
    0 ≤ both D j :=
  add_nonneg (five_nonneg (h false) j) (five_nonneg (h true) j)

private theorem both_antitone {D : Bool → ℕ → ℝ}
    (h : ∀ e, Antitone (D e)) :
    Antitone (both D) := by
  intro j k hjk
  exact add_le_add (five_antitone (h false) hjk)
    (five_antitone (h true) hjk)

private theorem both_weight {D : Bool → ℕ → ℝ} {A E : ℝ}
    (h : ∀ e (j i : ℕ), ((j : ℝ) - A - 1) * D e (j + i) ≤ 25 * E)
    (j : ℕ) :
    ((j : ℝ) - A - 1) * both D j ≤ 250 * E := by
  unfold both
  rw [mul_add]
  calc
    _ ≤ 125 * E + 125 * E :=
      add_le_add (five_weight (h false) j) (five_weight (h true) j)
    _ = 250 * E := by ring

private theorem both_drop (D : Bool → ℕ → ℝ) (j : ℕ) :
    both D j - both D (j + 1) =
      (D false j - D false (j + 5)) +
      (D true j - D true (j + 5)) := by
  rw [← five_drop, ← five_drop (D true)]
  unfold both
  ring

private theorem end_drop_le_both {D : Bool → ℕ → ℝ}
    (h : ∀ e, Antitone (D e)) (e : Bool) (j : ℕ) :
    D e j - D e (j + 5) ≤ both D j - both D (j + 1) := by
  rw [both_drop]
  have hdrop (s : Bool) : 0 ≤ D s j - D s (j + 5) :=
    sub_nonneg.mpr (h s (Nat.le_add_right j 5))
  cases e with
  | false => exact le_add_of_nonneg_right (hdrop true)
  | true => exact le_add_of_nonneg_left (hdrop false)

end Sums

theorem five_tails_pay_for_the_two_actual_residual_windows_at_every_single_drop :
    ∀ (X : Bool → Type u) [∀ e, MeasurableSpace (X e)]
    (ν : ∀ e, Measure (ℝ × X e)) (a b : Bool → ℝ) (A E : ℝ)
    (r : ∀ e, Lp F₄ 2 (ν e)),
    (∀ e, a e ≤ A) →
    (∀ e, ∀ᵐ p ∂ν e, p.1 ∈ Icc (a e) (b e)) →
    (∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν e) ≤ 25 * E) →
    let D := fun (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × X e | (j : ℝ) - 2 ≤ p.1}, ‖r e p‖ ^ 2 ∂ν e
    let Δ := fun (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × X e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν e
    let H := fun j : ℕ =>
      (∑ i ∈ Finset.range 5, D false (j + i)) +
      (∑ i ∈ Finset.range 5, D true (j + i))
    (∀ e, Antitone (D e)) ∧ (∀ j, 0 ≤ H j) ∧ Antitone H ∧
    (∀ j : ℕ, ((j : ℝ) - A - 1) * H j ≤ 250 * E) ∧
    ∀ e j, 0 ≤ Δ e j ∧ Δ e j ≤ H j - H (j + 1) := by
  intro X _ ν a b A E r ha ht hw D Δ H
  have hanti : ∀ e, Antitone (D e) := fun e => tail_antitone (r e)
  have hpos : ∀ e j, 0 ≤ D e j := fun e => tail_nonneg (r e)
  have hshift : ∀ e (j i : ℕ),
      ((j : ℝ) - A - 1) * D e (j + i) ≤ 25 * E :=
    fun e => shifted_weight_bound (r e) (ha e) (ht e) (hw e)
  refine ⟨hanti, both_nonneg hpos, both_antitone hanti, both_weight hshift, ?_⟩
  intro e j
  obtain ⟨h₀, h₁⟩ := window_drop (r e) j
  exact ⟨h₀, h₁.trans (end_drop_le_both hanti e j)⟩

private theorem checkedExpected :
  ∀ (X : Bool → Type u) [∀ e, MeasurableSpace (X e)]
    (ν : ∀ e, Measure (ℝ × X e)) (a b : Bool → ℝ) (A E : ℝ)
    (r : ∀ e, Lp F₄ 2 (ν e)),
    (∀ e, a e ≤ A) →
    (∀ e, ∀ᵐ p ∂ν e, p.1 ∈ Icc (a e) (b e)) →
    (∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν e) ≤ 25 * E) →
    let D := fun (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × X e | (j : ℝ) - 2 ≤ p.1}, ‖r e p‖ ^ 2 ∂ν e
    let Δ := fun (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × X e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν e
    let H := fun j : ℕ =>
      (∑ i ∈ Finset.range 5, D false (j + i)) +
      (∑ i ∈ Finset.range 5, D true (j + i))
    (∀ e, Antitone (D e)) ∧ (∀ j, 0 ≤ H j) ∧ Antitone H ∧
    (∀ j : ℕ, ((j : ℝ) - A - 1) * H j ≤ 250 * E) ∧
    ∀ e j, 0 ≤ Δ e j ∧ Δ e j ≤ H j - H (j + 1) := five_tails_pay_for_the_two_actual_residual_windows_at_every_single_drop.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFiveTailsPayForTheTwoActualResidualWindowsAtEverySingleDrop
