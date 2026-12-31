import KnotHolonomy.ProofExecution20261113.OriginalFiveTailsPayForTheTwoActualResidualWindowsAtEverySingleDrop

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
open OriginalFiveTailsPayForTheTwoActualResidualWindowsAtEverySingleDrop

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDecreaseInTheAdjustedPhysicalTailChoosesTheUnitAndItsScale

universe u

private theorem initial_estimate
    {w d c E h : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hbound : w * h ≤ 250 * E)
    (hgap : 2000 * c * E < w * d) :
    8 * c * h < d := by
  apply lt_of_mul_lt_mul_left _ hw.le
  calc
    w * (8 * c * h) = 8 * c * (w * h) := by ring
    _ ≤ 8 * c * (250 * E) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2000 * c * E := by ring
    _ < w * d := hgap

private theorem strict_step (f : ℕ → ℝ) {J t : ℕ}
    (hJ : J ≤ t) (h : f t < f J) :
    ∃ j, J ≤ j ∧ j < t ∧ f (j + 1) < f j := by
  by_contra! hmono
  have hle (k : ℕ) (hk : J ≤ k) : k ≤ t → f J ≤ f k := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      intro hkt
      exact (ih (Nat.le_of_succ_le hkt)).trans (hmono k hk hkt)
  exact (not_le.mpr h) (hle t hJ le_rfl)

/- Dividing only by the selected physical mass allows the window
of the residual to have zero mass. -/
private theorem scale_bounds {l u z : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hz : l ^ 4 * z < u) :
    let T := l / Real.sqrt u
    0 < T ∧ T ^ 2 * u = l ^ 2 ∧ T ^ 2 * z < 1 / l ^ 2 := by
  intro T
  have hT : 0 < T := div_pos hl (Real.sqrt_pos.2 hu)
  have heq : T ^ 2 * u = l ^ 2 := by
    unfold T
    rw [div_pow, Real.sq_sqrt hu.le, div_mul_cancel₀ _ hu.ne']
  refine ⟨hT, heq, ?_⟩
  apply (lt_div_iff₀ (show 0 < l ^ 2 by positivity)).2
  apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
  calc
    l ^ 2 * (T ^ 2 * z * l ^ 2) = T ^ 2 * (l ^ 4 * z) := by ring
    _ < T ^ 2 * u := mul_lt_mul_of_pos_left hz (pow_pos hT 2)
    _ = l ^ 2 * 1 := by rw [heq, mul_one]

private theorem select_unit
    (H V : ℕ → ℝ) (U Δ : Bool → ℕ → ℝ)
    {J t : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hJt : J < t) (hinit : 8 * c * H J < d)
    (hH : ∀ j, 0 ≤ H j) (ha : Antitone H)
    (hw : ∀ e j, 0 ≤ Δ e j ∧ Δ e j ≤ H j - H (j + 1))
    (hJ : d ≤ V J) (ht : V t < d / 2)
    (hU : ∀ j, J ≤ j → j < t → ∃ e, V j ≤ 2 * U e j + V (j + 1)) :
    ∃ (j : ℕ) (e : Bool), J ≤ j ∧ j < t ∧ 0 < U e j ∧
      0 ≤ Δ e j ∧ c * Δ e j < U e j ∧ Δ e j < d / (8 * c) := by
  let f := fun j => V j - 2 * c * H j
  have hdecr : f t < f J := by
    unfold f
    have hterm := mul_nonneg hc.le (hH t)
    linarith only [hterm, hinit, hJ, ht, hd]
  obtain ⟨j, hj, hjt, hstep⟩ := strict_step f hJt.le hdecr
  obtain ⟨e, he⟩ := hU j hj hjt
  obtain ⟨hz, hdrop⟩ := hw e j
  have hcost : c * Δ e j < U e j := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdrop hc.le) ?_
    unfold f at hstep
    linarith only [hstep, he]
  have hu := lt_of_le_of_lt (mul_nonneg hc.le hz) hcost
  refine ⟨j, e, hj, hjt, hu, hz, hcost, ?_⟩
  have hsmall : H J < d / (8 * c) := by
    apply (lt_div_iff₀ (show 0 < 8 * c by positivity)).2
    rw [mul_comm]
    exact hinit
  exact lt_of_le_of_lt
    (hdrop.trans ((sub_le_self _ (hH (j + 1))).trans (ha hj))) hsmall

theorem one_decrease_in_the_adjusted_physical_tail_chooses_the_unit_and_its_scale :
    ∀ (X : Bool → Type u) [∀ e, MeasurableSpace (X e)]
    (ν : ∀ e, Measure (ℝ × X e)) (a b : Bool → ℝ) (A E : ℝ)
    (r : ∀ e, Lp F₄ 2 (ν e)),
    (∀ e, a e ≤ A) →
    (∀ e, ∀ᵐ p ∂ν e, p.1 ∈ Icc (a e) (b e)) →
    (∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν e) ≤ 25 * E) →
    let Δ := fun (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × X e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν e
    ∀ (V : ℕ → ℝ) (U : Bool → ℕ → ℝ) (J t : ℕ) (d l : ℝ),
    0 < d → 0 < l → J < t → A + 1 < (J : ℝ) →
    2000 * l ^ 4 * E < ((J : ℝ) - A - 1) * d →
    d ≤ V J → V t < d / 2 →
    (∀ j, J ≤ j → j < t → ∃ e, V j ≤ 2 * U e j + V (j + 1)) →
    ∃ (j : ℕ) (e : Bool), J ≤ j ∧ j < t ∧ 0 < U e j ∧
      0 ≤ Δ e j ∧ l ^ 4 * Δ e j < U e j ∧ Δ e j < d / (8 * l ^ 4) ∧
      let T := l / Real.sqrt (U e j)
      0 < T ∧ T ^ 2 * U e j = l ^ 2 ∧ T ^ 2 * Δ e j < 1 / l ^ 2 := by
  intro X _ ν a b A E r ha ht hw Δ V U J t d l hd hl hJt hA hgap hJ hend hU
  let D := fun (e : Bool) (j : ℕ) =>
    ∫ p in {p : ℝ × X e | (j : ℝ) - 2 ≤ p.1}, ‖r e p‖ ^ 2 ∂ν e
  let H := fun j : ℕ =>
    (∑ i ∈ Finset.range 5, D false (j + i)) +
    (∑ i ∈ Finset.range 5, D true (j + i))
  obtain ⟨_, hpos, hanti, hweight, hdrop⟩ :=
    five_tails_pay_for_the_two_actual_residual_windows_at_every_single_drop
      X ν a b A E r ha ht hw
  have hc : 0 < l ^ 4 := pow_pos hl 4
  have hbase : 0 < (J : ℝ) - A - 1 := by linarith only [hA]
  have hinit : 8 * l ^ 4 * H J < d :=
    initial_estimate hbase hc (hweight J) hgap
  obtain ⟨j, e, hj, hjt, hu, hz, hcost, hsmall⟩ :=
    select_unit H V U Δ hd hc hJt hinit hpos hanti hdrop hJ hend hU
  exact ⟨j, e, hj, hjt, hu, hz, hcost, hsmall, scale_bounds hl hu hcost⟩

private theorem checkedExpected :
  ∀ (X : Bool → Type u) [∀ e, MeasurableSpace (X e)]
    (ν : ∀ e, Measure (ℝ × X e)) (a b : Bool → ℝ) (A E : ℝ)
    (r : ∀ e, Lp F₄ 2 (ν e)),
    (∀ e, a e ≤ A) →
    (∀ e, ∀ᵐ p ∂ν e, p.1 ∈ Icc (a e) (b e)) →
    (∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν e) ≤ 25 * E) →
    let Δ := fun (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × X e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν e
    ∀ (V : ℕ → ℝ) (U : Bool → ℕ → ℝ) (J t : ℕ) (d l : ℝ),
    0 < d → 0 < l → J < t → A + 1 < (J : ℝ) →
    2000 * l ^ 4 * E < ((J : ℝ) - A - 1) * d →
    d ≤ V J → V t < d / 2 →
    (∀ j, J ≤ j → j < t → ∃ e, V j ≤ 2 * U e j + V (j + 1)) →
    ∃ (j : ℕ) (e : Bool), J ≤ j ∧ j < t ∧ 0 < U e j ∧
      0 ≤ Δ e j ∧ l ^ 4 * Δ e j < U e j ∧ Δ e j < d / (8 * l ^ 4) ∧
      let T := l / Real.sqrt (U e j)
      0 < T ∧ T ^ 2 * U e j = l ^ 2 ∧ T ^ 2 * Δ e j < 1 / l ^ 2 := one_decrease_in_the_adjusted_physical_tail_chooses_the_unit_and_its_scale.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDecreaseInTheAdjustedPhysicalTailChoosesTheUnitAndItsScale
