import KnotHolonomy.ProofExecution20261113.OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open Set
open scoped BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeAdjacentSlabsGiveBothBoundsOnEveryActualEndLift

private theorem adjacent_slab (a j N : ℕ) (ha : a + 2 ≤ j) (hN : j + 4 ≤ N)
    (t : ℝ) (hl : (j : ℝ) - 1 < t) (hr : t < (j : ℝ) + 2) :
    ∃ k : ℕ, a + 1 ≤ k ∧ k + 3 ≤ N ∧ (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
  rcases le_total t (j : ℝ) with h | h
  · have hj : 1 ≤ j := by omega
    refine ⟨j - 1, by omega, by omega, ?_⟩
    rw [Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
    exact ⟨hl.le, h⟩
  rcases le_total t ((j : ℝ) + 1) with h' | h'
  · exact ⟨j, by omega, by omega, h, h'⟩
  refine ⟨j + 1, by omega, by omega, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨h', by linarith⟩

theorem the_three_adjacent_slabs_give_both_bounds_on_every_actual_end_lift :
  ∀ (Y : Type) (enc : ℝ × Y → E4) (W : Set E4) (π₀ : ℕ → E4 → ℝ × Y)
    (g : ℕ → E4 → Quaternion ℝ) (η : ℝ) (a : ℕ) (N j₀ len j : ℕ → ℕ) (s : E4 → ℝ),
    (∀ n, a + 2 ≤ j n ∧ j n + 4 ≤ N n) →
    (∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ)) →
    (∀ n k : ℕ, a + 1 ≤ k → k + 3 ≤ N n →
      ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y, ‖g n (enc (t, y))‖ ≤ 2) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    (∀ n, ∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y,
      let w := g n (enc (t, y))
      5 / 32 ≤ ‖(1 - global_q n t) • (η • w) + global_q n t • (1 : Quaternion ℝ)‖ ^ 2) →
    (∀ n z, z ∈ W → global_q n (π₀ n z).1 = q n z) →
    ∀ n z, z ∈ W → ‖g n (enc (π₀ n z))‖ ≤ 2 ∧
      5 / 32 ≤ ‖(1 - q n z) • (η • g n (enc (π₀ n z))) + q n z • (1 : Quaternion ℝ)‖ ^ 2 := by
  intro Y enc W π₀ g η a N j₀ len j s hj hπ hslab θ global_q q hprotected heq n z hz
  obtain ⟨ha, hN⟩ := hj n
  obtain ⟨hleft, hright⟩ := (hπ n hz).1
  obtain ⟨k, hk, hkN, hkt, htk⟩ :=
    adjacent_slab a (j n) (N n) ha hN (π₀ n z).1 hleft hright
  have hak : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨hslab n k hk hkN (π₀ n z).1 hkt htk (π₀ n z).2, ?_⟩
  rw [← heq n z hz]
  exact hprotected n (π₀ n z).1 (hak.trans hkt) (π₀ n z).2

private theorem checkedExpected :
  ∀ (Y : Type) (enc : ℝ × Y → E4) (W : Set E4) (π₀ : ℕ → E4 → ℝ × Y)
    (g : ℕ → E4 → Quaternion ℝ) (η : ℝ) (a : ℕ) (N j₀ len j : ℕ → ℕ) (s : E4 → ℝ),
    (∀ n, a + 2 ≤ j n ∧ j n + 4 ≤ N n) →
    (∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ)) →
    (∀ n k : ℕ, a + 1 ≤ k → k + 3 ≤ N n →
      ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y, ‖g n (enc (t, y))‖ ≤ 2) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    (∀ n, ∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y,
      let w := g n (enc (t, y))
      5 / 32 ≤ ‖(1 - global_q n t) • (η • w) + global_q n t • (1 : Quaternion ℝ)‖ ^ 2) →
    (∀ n z, z ∈ W → global_q n (π₀ n z).1 = q n z) →
    ∀ n z, z ∈ W → ‖g n (enc (π₀ n z))‖ ≤ 2 ∧
      5 / 32 ≤ ‖(1 - q n z) • (η • g n (enc (π₀ n z))) + q n z • (1 : Quaternion ℝ)‖ ^ 2 := the_three_adjacent_slabs_give_both_bounds_on_every_actual_end_lift

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeAdjacentSlabsGiveBothBoundsOnEveryActualEndLift
