import KnotHolonomy.ProofExecution20261113.OriginalTheLastSignedUnitsProtectTheActualSmoothRampEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalTheSameRampHasOneRescaledDerivativeOnEveryLift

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
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

open KnotHolonomy.ProofExecution20261113.OriginalTheLastSignedUnitsProtectTheActualSmoothRampEverywhere
open KnotHolonomy.ProofExecution20261113.OriginalTheSameRampHasOneRescaledDerivativeOnEveryLift

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualEndRowsAreProtectedAcrossTheEntireTimeRamp

theorem both_actual_end_rows_are_protected_across_the_entire_time_ramp :
    ∀ (Y : Bool → Type) (N : ℕ → ℕ),
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
    ∀ a : ℕ, 3 ≤ a →
    ∀ φ : ℕ → ℕ, StrictMono φ → (∀ i, a ≤ φ i) →
    ∀ (g : ∀ e, ℕ → ℝ × Y e → Quat) (ε : Bool → ℝ),
    (∀ e, ε e = 1 ∨ ε e = -1) →
    (∀ i e, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N (φ i) →
      ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), ∀ y : Y e,
        1 / 2 ≤ ‖g e i (t, y)‖ ∧ ‖g e i (t, y)‖ ≤ 2) →
    (∀ i e, ∀ d : ℕ, d < L (φ i) → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g e i (s.val + ((j₀ (φ i) + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε e • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) →
    (∀ i e,
      let n := φ i
      let Q := q n
      let V := fun t y => (1 - Q t) • (ε e • g e i (t, y)) + Q t • (1 : Quat)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y e,
        5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
      (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
        Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
          p t y = ‖g e i (t, y)‖⁻¹ • (ε e • g e i (t, y))) ∧
      (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
        Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
      ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
        ∀ r X : Fin 4 → Quat, (∀ k, (X k).re = 0) →
        let w := ε e • g e i (t, y)
        let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
          (if k = 0 then deriv Q t else 0) • (1 - w)
        let b := fun k =>
          -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
        p t y = 1 ∧ b = X) ∧
    ∀ i (d : ℕ), d < L (φ i) →
      let n := φ i
      let j := j₀ n + d
      ∀ (O : Set E₄) (s : E₄ → ℝ), IsOpen O → ContDiffOn ℝ ∞ s O →
        MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
        let Q := fun z => q n (s z + (j : ℝ) - 3)
        ContDiffOn ℝ ∞ Q O ∧
        ∀ z ∈ O, 0 ≤ Q z ∧ Q z ≤ 1 ∧
          Q z = ((j : ℝ) - (j₀ n : ℝ) + θ (s z)) / (L n : ℝ) ∧
          (L n : ℝ) • fderiv ℝ Q z = fderiv ℝ (θ ∘ s) z := by
  intro Y N L j₀ θ q hN a ha φ _hφ han g ε hε hb hramp
  constructor
  · intro i e
    exact the_last_signed_units_protect_the_actual_smooth_ramp_everywhere
      (Y e) a (φ i) (N (φ i)) ha (han i) (hN (φ i))
      (g e i) (ε e) (hε e) (hb i e) (hramp i e)
  · intro i d hd n j
    have hj : j₀ n ≤ j := Nat.le_add_right _ _
    have hjL : j < j₀ n + L n := Nat.add_lt_add_left hd (j₀ n)
    exact the_same_ramp_has_one_rescaled_derivative_on_every_lift
      (j₀ n) (L n) (Nat.succ_pos n) j hj hjL

private theorem checkedExpected :
  ∀ (Y : Bool → Type) (N : ℕ → ℕ),
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
    ∀ a : ℕ, 3 ≤ a →
    ∀ φ : ℕ → ℕ, StrictMono φ → (∀ i, a ≤ φ i) →
    ∀ (g : ∀ e, ℕ → ℝ × Y e → Quat) (ε : Bool → ℝ),
    (∀ e, ε e = 1 ∨ ε e = -1) →
    (∀ i e, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N (φ i) →
      ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), ∀ y : Y e,
        1 / 2 ≤ ‖g e i (t, y)‖ ∧ ‖g e i (t, y)‖ ≤ 2) →
    (∀ i e, ∀ d : ℕ, d < L (φ i) → ∀ s : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g e i (s.val + ((j₀ (φ i) + d - 3 : ℕ) : ℝ), y)
        let v := (1 - r) • (ε e • w) + r • (1 : Quat)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) →
    (∀ i e,
      let n := φ i
      let Q := q n
      let V := fun t y => (1 - Q t) • (ε e • g e i (t, y)) + Q t • (1 : Quat)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y e,
        5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
      (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
        Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
          p t y = ‖g e i (t, y)‖⁻¹ • (ε e • g e i (t, y))) ∧
      (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
        Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
      ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
        ∀ r X : Fin 4 → Quat, (∀ k, (X k).re = 0) →
        let w := ε e • g e i (t, y)
        let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
          (if k = 0 then deriv Q t else 0) • (1 - w)
        let b := fun k =>
          -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
        p t y = 1 ∧ b = X) ∧
    ∀ i (d : ℕ), d < L (φ i) →
      let n := φ i
      let j := j₀ n + d
      ∀ (O : Set E₄) (s : E₄ → ℝ), IsOpen O → ContDiffOn ℝ ∞ s O →
        MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
        let Q := fun z => q n (s z + (j : ℝ) - 3)
        ContDiffOn ℝ ∞ Q O ∧
        ∀ z ∈ O, 0 ≤ Q z ∧ Q z ≤ 1 ∧
          Q z = ((j : ℝ) - (j₀ n : ℝ) + θ (s z)) / (L n : ℝ) ∧
          (L n : ℝ) • fderiv ℝ Q z = fderiv ℝ (θ ∘ s) z := both_actual_end_rows_are_protected_across_the_entire_time_ramp

end KnotHolonomy.ProofExecution20261113.OriginalBothActualEndRowsAreProtectedAcrossTheEntireTimeRamp
