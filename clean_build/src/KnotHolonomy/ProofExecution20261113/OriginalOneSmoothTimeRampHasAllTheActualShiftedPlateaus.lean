import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000
open KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus

private def averageRamp (θ : ℝ → ℝ) (j₀ L : ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)

private theorem smoothAverage (θ : ℝ → ℝ) (j₀ L : ℕ)
    (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (averageRamp θ j₀ L) := by
  unfold averageRamp
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _hi
  exact hθ.fun_comp ((contDiff_id.sub contDiff_const).add contDiff_const)

private theorem boundedAverage (θ : ℝ → ℝ) (j₀ L : ℕ)
    (hL : 0 < L) (hb : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1) (t : ℝ) :
    0 ≤ averageRamp θ j₀ L t ∧ averageRamp θ j₀ L t ≤ 1 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  unfold averageRamp
  constructor
  · apply div_nonneg _ hl.le
    exact Finset.sum_nonneg fun i _ => (hb _).1
  · apply (div_le_iff₀ hl).2
    calc
      _ ≤ ∑ _i ∈ Finset.range L, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hb _).2
      _ = 1 * (L : ℝ) := by simp

private theorem beforeAverage (θ : ℝ → ℝ) (j₀ L : ℕ)
    (hzero : ∀ s, s ≤ 25 / 8 → θ s = 0)
    (t : ℝ) (ht : t ≤ (j₀ : ℝ) + 1 / 8) :
    averageRamp θ j₀ L t = 0 := by
  have hs : (∑ i ∈ Finset.range L,
      θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _hi
    apply hzero
    linarith only [ht, Nat.cast_nonneg (α := ℝ) i]
  unfold averageRamp
  rw [hs, zero_div]

private theorem afterAverage (θ : ℝ → ℝ) (j₀ L : ℕ)
    (hL : 0 < L) (hone : ∀ s, 27 / 8 ≤ s → θ s = 1)
    (t : ℝ) (ht : (j₀ : ℝ) + (L : ℝ) - 1 + 3 / 8 ≤ t) :
    averageRamp θ j₀ L t = 1 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : (∑ i ∈ Finset.range L,
      θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) = (L : ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.range L, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiL : i + 1 ≤ L := Finset.mem_range.mp hi
        have hiL' : (i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hiL
        apply hone
        linarith only [ht, hiL']
      _ = (L : ℝ) := by simp
  unfold averageRamp
  rw [hs, div_self hl.ne']

/-- Only the term at k survives between the full prefix and the zero suffix. -/
private theorem singleActiveTerm (f : ℕ → ℝ) (k L : ℕ) (hk : k < L)
    (hbefore : ∀ i, i < k → f i = 1)
    (hafter : ∀ i, k < i → f i = 0) :
    ∑ i ∈ Finset.range L, f i = (k : ℝ) + f k := by
  have hp : ∑ i ∈ Finset.range k, f i = (k : ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => hbefore i (Finset.mem_range.mp hi)
      _ = (k : ℝ) := by simp
  have hs : (∑ i ∈ Finset.range (L - (k + 1)), f (k + 1 + i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _hi
    exact hafter _ (by omega)
  have hsplit : L = k + 1 + (L - (k + 1)) := by omega
  calc
    _ = ∑ i ∈ Finset.range (k + 1 + (L - (k + 1))), f i :=
      congrArg (fun n => ∑ i ∈ Finset.range n, f i) hsplit
    _ = (k : ℝ) + f k := by
      rw [Finset.sum_range_add, Finset.sum_range_succ, hp, hs, add_zero]

private theorem activeWindow (θ : ℝ → ℝ) (j₀ L j : ℕ)
    (hzero : ∀ s, s ≤ 25 / 8 → θ s = 0)
    (hone : ∀ s, 27 / 8 ≤ s → θ s = 1)
    (hj : j₀ ≤ j) (hjL : j < j₀ + L) :
    EqOn (fun x : ℝ => averageRamp θ j₀ L (x + (j : ℝ) - 3))
      (fun x => ((j : ℝ) - (j₀ : ℝ) + θ x) / (L : ℝ))
      (Ioo (5 / 2 : ℝ) (129 / 32)) := by
  intro s hs
  let k := j - j₀
  have hk : k < L := by unfold k; omega
  have hk' : (k : ℝ) = (j : ℝ) - (j₀ : ℝ) := Nat.cast_sub hj
  let f := fun i : ℕ => θ (s + (j : ℝ) - 3 - ((j₀ : ℝ) + (i : ℝ)) + 3)
  have hbefore : ∀ i, i < k → f i = 1 := by
    intro i hi
    have hd : (i : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show i + 1 ≤ k from hi)
    apply hone
    linarith only [hs.1, hk', hd]
  have hafter : ∀ i, k < i → f i = 0 := by
    intro i hi
    have hd : (k : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast (show k + 1 ≤ i from hi)
    apply hzero
    linarith only [hs.2, hk', hd]
  have hhere : f k = θ s := by
    unfold f
    congr 1
    linarith only [hk']
  change (∑ i ∈ Finset.range L, f i) / (L : ℝ) =
    ((j : ℝ) - (j₀ : ℝ) + θ s) / (L : ℝ)
  rw [singleActiveTerm f k L hk hbefore hafter, hhere, hk']

private theorem constantWindow (f : ℝ → ℝ) (c s : ℝ)
    (hs : s ∈ Ioo (5 / 2 : ℝ) (129 / 32))
    (he : EqOn f (fun _ => c) (Ioo (5 / 2 : ℝ) (129 / 32))) :
    f s = c ∧ deriv f s = 0 := by
  have he' : f =ᶠ[𝓝 s] fun _ => c :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hx => he hx
  exact ⟨he hs, he'.deriv_eq.trans (deriv_const _ _)⟩

private theorem differentiatedWindow (f θ : ℝ → ℝ) (c l s : ℝ)
    (hl : 0 < l) (hs : s ∈ Ioo (5 / 2 : ℝ) (129 / 32))
    (he : EqOn f (fun x => (c + θ x) / l) (Ioo (5 / 2 : ℝ) (129 / 32))) :
    f s = (c + θ s) / l ∧ l * deriv f s = deriv θ s := by
  have he' : f =ᶠ[𝓝 s] fun x => (c + θ x) / l :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hx => he hx
  refine ⟨he hs, ?_⟩
  rw [he'.deriv_eq, deriv_div_const, deriv_const_add, mul_comm, div_mul_cancel₀ _ hl.ne']

theorem one_smooth_time_ramp_has_all_the_actual_shifted_plateaus :
  ∀ (j₀ L : ℕ), 0 < L →
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun t : ℝ =>
      (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ q ∧
    (∀ t, 0 ≤ q t ∧ q t ≤ 1) ∧
    (∀ t : ℝ, t ≤ (j₀ : ℝ) + 1 / 8 → q t = 0) ∧
    (∀ t : ℝ, (j₀ : ℝ) + (L : ℝ) - 1 + 3 / 8 ≤ t → q t = 1) ∧
    ∀ j : ℕ, ∀ s ∈ Ioo (5 / 2 : ℝ) (129 / 32),
      let shift := fun x : ℝ => q (x + (j : ℝ) - 3)
      (j < j₀ → shift s = 0 ∧ deriv shift s = 0) ∧
      (j₀ + L ≤ j → shift s = 1 ∧ deriv shift s = 0) ∧
      (j₀ ≤ j → j < j₀ + L →
        shift s = ((j : ℝ) - (j₀ : ℝ) + θ s) / (L : ℝ) ∧
        (L : ℝ) * deriv shift s = deriv θ s) := by
  intro j₀ L hL θ q
  have hθ : ContDiff ℝ ∞ θ :=
    (tailCutoff_contDiff (25 / 2)).fun_comp (contDiff_const.mul contDiff_id)
  have hb : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 :=
    fun s => tailCutoff_bounds (25 / 2) (4 * s)
  have hzero : ∀ s, s ≤ 25 / 8 → θ s = 0 := by
    intro s hs
    exact tailCutoff_zero (25 / 2) (4 * s) (by linarith only [hs])
  have hone : ∀ s, 27 / 8 ≤ s → θ s = 1 := by
    intro s hs
    exact tailCutoff_one (25 / 2) (4 * s) (by linarith only [hs])
  have hleft : ∀ t : ℝ, t ≤ (j₀ : ℝ) + 1 / 8 → q t = 0 :=
    beforeAverage θ j₀ L hzero
  have hright : ∀ t : ℝ, (j₀ : ℝ) + (L : ℝ) - 1 + 3 / 8 ≤ t → q t = 1 :=
    afterAverage θ j₀ L hL hone
  refine ⟨hθ, smoothAverage θ j₀ L hθ, boundedAverage θ j₀ L hL hb,
    hleft, hright, ?_⟩
  intro j s hs shift
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    have hj' : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by
      exact_mod_cast (show j + 1 ≤ j₀ from hj)
    apply constantWindow shift 0 s hs
    intro x hx
    apply hleft
    linarith only [hj', hx.2]
  · intro hj
    have hj' : (j₀ : ℝ) + (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    apply constantWindow shift 1 s hs
    intro x hx
    apply hright
    linarith only [hj', hx.1]
  · intro hj hjL
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    exact differentiatedWindow shift θ ((j : ℝ) - (j₀ : ℝ)) (L : ℝ) s hl hs
      (activeWindow θ j₀ L j hzero hone hj hjL)

private theorem checkedExpected :
  ∀ (j₀ L : ℕ), 0 < L →
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun t : ℝ =>
      (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ q ∧
    (∀ t, 0 ≤ q t ∧ q t ≤ 1) ∧
    (∀ t : ℝ, t ≤ (j₀ : ℝ) + 1 / 8 → q t = 0) ∧
    (∀ t : ℝ, (j₀ : ℝ) + (L : ℝ) - 1 + 3 / 8 ≤ t → q t = 1) ∧
    ∀ j : ℕ, ∀ s ∈ Ioo (5 / 2 : ℝ) (129 / 32),
      let shift := fun x : ℝ => q (x + (j : ℝ) - 3)
      (j < j₀ → shift s = 0 ∧ deriv shift s = 0) ∧
      (j₀ + L ≤ j → shift s = 1 ∧ deriv shift s = 0) ∧
      (j₀ ≤ j → j < j₀ + L →
        shift s = ((j : ℝ) - (j₀ : ℝ) + θ s) / (L : ℝ) ∧
        (L : ℝ) * deriv shift s = deriv θ s) := one_smooth_time_ramp_has_all_the_actual_shifted_plateaus

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus
