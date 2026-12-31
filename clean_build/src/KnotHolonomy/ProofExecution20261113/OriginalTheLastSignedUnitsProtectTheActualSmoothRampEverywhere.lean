import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalTheLastQuaternionRampGivesTheseSameRowsAndReturnsTheIdentity

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
local notation "Quat" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus
open KnotHolonomy.ProofExecution20261113.OriginalTheLastQuaternionRampGivesTheseSameRowsAndReturnsTheIdentity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLastSignedUnitsProtectTheActualSmoothRampEverywhere

private theorem signed_norm (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (w : Quat) :
    ‖ε • w‖ = ‖w‖ := by
  rcases hε with rfl | rfl <;> simp

private theorem before_norm (w : Quat) (ε q : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hq : q = 0)
    (hb : 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2) :
    let V := (1 - q) • (ε • w) + q • (1 : Quat)
    5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro V
  have he : V = ε • w := by simp [V, hq]
  rw [he, signed_norm ε hε w]
  refine ⟨?_, hb.2⟩
  nlinarith only [hb.1, sq_nonneg (‖w‖ - 1 / 2)]

private theorem after_norm (w : Quat) (q : ℝ) (hq : q = 1) :
    let V := (1 - q) • w + q • (1 : Quat)
    5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro V
  have he : V = 1 := by simp [V, hq]
  rw [he, norm_one]
  norm_num

private theorem unit_of_lower_bound (w : Quat) (hw : 5 / 32 ≤ ‖w‖ ^ 2) :
    ‖‖w‖⁻¹ • w‖ = 1 := by
  have hp : 0 < ‖w‖ := by
    apply lt_of_le_of_ne (norm_nonneg w)
    intro he
    rw [← he] at hw
    norm_num at hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private theorem left_critical (q : ℝ → ℝ) (hb : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (t : ℝ) (ht : q t = 0) : deriv q t = 0 := by
  have he : IsLocalMin q t :=
    Filter.Eventually.of_forall fun x => ht.le.trans (hb x).1
  exact he.deriv_eq_zero

private theorem right_critical (q : ℝ → ℝ) (hb : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (t : ℝ) (ht : q t = 1) : deriv q t = 0 := by
  have he : IsLocalMax q t :=
    Filter.Eventually.of_forall fun x => (hb x).2.trans ht.ge
  exact he.deriv_eq_zero

/-- Keep the subtraction in the chart shift in ℕ, as in the signed input. -/
private theorem chart_read (j₀ L j : ℕ) (hbase : 3 ≤ j₀)
    (hj : j₀ ≤ j) (hjL : j < j₀ + L)
    (t : ℝ) (ht : t ∈ Icc (j : ℝ) ((j : ℝ) + 1)) :
    ∃ d : ℕ, d < L ∧ ∃ s : ↥(Icc (3 : ℝ) 4),
      s.val + ((j₀ + d - 3 : ℕ) : ℝ) = t := by
  let d := j - j₀
  have hd : d < L := by unfold d; omega
  have hadd : j₀ + d = j := by unfold d; omega
  have h3 : 3 ≤ j := hbase.trans hj
  have hcast : ((j₀ + d - 3 : ℕ) : ℝ) = (j : ℝ) - 3 := by
    rw [hadd, Nat.cast_sub h3]
    norm_num
  have hs : t - (j : ℝ) + 3 ∈ Icc (3 : ℝ) 4 := by
    constructor
    · linarith only [ht.1]
    · linarith only [ht.2]
  refine ⟨d, hd, ⟨_, hs⟩, ?_⟩
  change t - (j : ℝ) + 3 + ((j₀ + d - 3 : ℕ) : ℝ) = t
  rw [hcast]
  ring

private theorem actual_floor (a : ℕ) (t : ℝ) (ht : (a : ℝ) + 1 ≤ t) :
    a + 1 ≤ ⌊t⌋₊ ∧ t ∈ Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) := by
  have ht0 : 0 ≤ t := by linarith only [ht, Nat.cast_nonneg (α := ℝ) a]
  refine ⟨Nat.le_floor ?_, Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
  simpa only [Nat.cast_add, Nat.cast_one] using ht

private theorem protected_value
    (Y : Type) (a N j₀ L : ℕ) (hbase : 3 ≤ j₀) (hend : j₀ + L + 3 = N)
    (q : ℝ → ℝ) (hbound : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hleft : ∀ t : ℝ, t ≤ (j₀ : ℝ) + 1 / 8 → q t = 0)
    (hright : ∀ t : ℝ, (j₀ : ℝ) + (L : ℝ) - 1 + 3 / 8 ≤ t → q t = 1)
    (g : ℝ × Y → Quat) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N →
      ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), ∀ y : Y,
        1 / 2 ≤ ‖g (t, y)‖ ∧ ‖g (t, y)‖ ≤ 2)
    (hramp : ∀ d : ℕ, d < L → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g (s.val + ((j₀ + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2)
    (t : ℝ) (ht : (a : ℝ) + 1 ≤ t) (y : Y) :
    let v := (1 - q t) • (ε • g (t, y)) + q t • (1 : Quat)
    5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2 := by
  obtain ⟨ha, hu⟩ := actual_floor a t ht
  by_cases hbefore : ⌊t⌋₊ < j₀
  · have hj : (⌊t⌋₊ : ℝ) + 1 ≤ (j₀ : ℝ) := by
      exact_mod_cast (show ⌊t⌋₊ + 1 ≤ j₀ from hbefore)
    have hq := hleft t (by linarith only [hu.2, hj])
    exact before_norm (g (t, y)) ε (q t) hε hq
      (hb ⌊t⌋₊ ha (by omega) t hu y)
  by_cases hafter : j₀ + L ≤ ⌊t⌋₊
  · have hj : (j₀ : ℝ) + (L : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hafter
    have hq := hright t (by linarith only [hu.1, hj])
    exact after_norm (ε • g (t, y)) (q t) hq
  obtain ⟨d, hd, s, hs⟩ :=
    chart_read j₀ L ⌊t⌋₊ hbase (le_of_not_gt hbefore) (lt_of_not_ge hafter) t hu
  have hw := hramp d hd s y (q t) (hbound t)
  rw [hs] at hw
  exact hw

theorem the_last_signed_units_protect_the_actual_smooth_ramp_everywhere :
    ∀ (Y : Type) (a n N : ℕ), 3 ≤ a → a ≤ n →
    let L := n + 1
    n + L + 12 + L ^ 6 ≤ N →
    let j₀ := N - L - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun t : ℝ =>
      (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ∀ (g : ℝ × Y → Quat) (ε : ℝ), (ε = 1 ∨ ε = -1) →
    (∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N →
      ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), ∀ y : Y,
        1 / 2 ≤ ‖g (t, y)‖ ∧ ‖g (t, y)‖ ≤ 2) →
    (∀ d : ℕ, d < L → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g (s.val + ((j₀ + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) →
    let V := fun t y => (1 - q t) • (ε • g (t, y)) + q t • (1 : Quat)
    let p := fun t y => ‖V t y‖⁻¹ • V t y
    ContDiff ℝ ∞ q ∧
    (∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y,
      5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
    (∀ t : ℝ, t ≤ (j₀ : ℝ) + 1 / 8 →
      q t = 0 ∧ deriv q t = 0 ∧ ∀ y : Y,
        p t y = ‖g (t, y)‖⁻¹ • (ε • g (t, y))) ∧
    (∀ t : ℝ, (N : ℝ) - 13 / 4 ≤ t →
      q t = 1 ∧ deriv q t = 0 ∧ ∀ y : Y, p t y = 1) ∧
    ∀ (t : ℝ) (y : Y), q t = 1 → deriv q t = 0 →
      ∀ r X : Fin 4 → Quat, (∀ k, (X k).re = 0) →
      let w := ε • g (t, y)
      let D := fun k => (1 - q t) • (ε • r k) - q t • X k +
        (if k = 0 then deriv q t else 0) • (1 - w)
      let b := fun k =>
        -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
      p t y = 1 ∧ b = X := by
  intro Y a n N ha han L hN j₀ θ q g ε hε hb hramp V p
  have hL : 0 < L := Nat.succ_pos n
  have hbase : 3 ≤ j₀ := by unfold j₀; omega
  have hend : j₀ + L + 3 = N := by unfold j₀; omega
  obtain ⟨_, hq, hbound, hleft, hright, _⟩ :=
    one_smooth_time_ramp_has_all_the_actual_shifted_plateaus j₀ L hL
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · intro t ht y
    have hv : 5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 :=
      protected_value Y a N j₀ L hbase hend q hbound hleft hright
        g ε hε hb hramp t ht y
    exact ⟨hv.1, hv.2, unit_of_lower_bound (V t y) hv.1⟩
  · intro t ht
    have he : q t = 0 := hleft t ht
    refine ⟨he, left_critical q hbound t he, ?_⟩
    intro y
    have hv : V t y = ε • g (t, y) := by simp [V, he]
    dsimp only [p]
    rw [hv, signed_norm ε hε]
  · intro t ht
    have hc : (j₀ : ℝ) + (L : ℝ) + 3 = (N : ℝ) := by exact_mod_cast hend
    have he : q t = 1 := hright t (by linarith only [ht, hc])
    refine ⟨he, right_critical q hbound t he, ?_⟩
    intro y
    have hv : V t y = 1 := by simp [V, he]
    simp [p, hv]
  · intro t y he hd r X hX w D b
    have hgram : (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * 1 =
        ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by simp
    have hres :=
      the_last_quaternion_ramp_gives_these_same_rows_and_returns_the_identity
        1 zero_lt_one 1 1 1 hgram (one_mul _)
        (LinearIsometryEquiv.refl ℝ Quat) rfl (fun _ _ => rfl)
        w (fun k => ε • r k) X (q t) (deriv q t) hX
    exact hres.2.2.2 he hd

private theorem checkedExpected :
  ∀ (Y : Type) (a n N : ℕ), 3 ≤ a → a ≤ n →
    let L := n + 1
    n + L + 12 + L ^ 6 ≤ N →
    let j₀ := N - L - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun t : ℝ =>
      (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ∀ (g : ℝ × Y → Quat) (ε : ℝ), (ε = 1 ∨ ε = -1) →
    (∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N →
      ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), ∀ y : Y,
        1 / 2 ≤ ‖g (t, y)‖ ∧ ‖g (t, y)‖ ≤ 2) →
    (∀ d : ℕ, d < L → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g (s.val + ((j₀ + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) →
    let V := fun t y => (1 - q t) • (ε • g (t, y)) + q t • (1 : Quat)
    let p := fun t y => ‖V t y‖⁻¹ • V t y
    ContDiff ℝ ∞ q ∧
    (∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y,
      5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
    (∀ t : ℝ, t ≤ (j₀ : ℝ) + 1 / 8 →
      q t = 0 ∧ deriv q t = 0 ∧ ∀ y : Y,
        p t y = ‖g (t, y)‖⁻¹ • (ε • g (t, y))) ∧
    (∀ t : ℝ, (N : ℝ) - 13 / 4 ≤ t →
      q t = 1 ∧ deriv q t = 0 ∧ ∀ y : Y, p t y = 1) ∧
    ∀ (t : ℝ) (y : Y), q t = 1 → deriv q t = 0 →
      ∀ r X : Fin 4 → Quat, (∀ k, (X k).re = 0) →
      let w := ε • g (t, y)
      let D := fun k => (1 - q t) • (ε • r k) - q t • X k +
        (if k = 0 then deriv q t else 0) • (1 - w)
      let b := fun k =>
        -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
      p t y = 1 ∧ b = X := the_last_signed_units_protect_the_actual_smooth_ramp_everywhere

end KnotHolonomy.ProofExecution20261113.OriginalTheLastSignedUnitsProtectTheActualSmoothRampEverywhere
