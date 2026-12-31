import KnotHolonomy.ProofExecution20261113.OriginalTheThreeAdjacentSlabsGiveBothBoundsOnEveryActualEndLift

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

open OriginalTheThreeAdjacentSlabsGiveBothBoundsOnEveryActualEndLift

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSlabSelectionCarriesItsOwnProtectedBoundsAlongEveryLateChart

theorem the_slab_selection_carries_its_own_protected_bounds_along_every_late_chart :
  ∀ (Y : Type) (enc : ℝ × Y → E4) (W : Set E4) (π₀ : ℕ → E4 → ℝ × Y)
    (g : ℕ → E4 → Quaternion ℝ) (η : ℝ) (a : ℕ) (N j₀ len j : ℕ → ℕ) (s : E4 → ℝ) (c : ℕ → ℝ),
    (∀ n, a + 2 ≤ j n) →
    (∀ n, j₀ n = N n - len n - 3) →
    (∀ n, len n + 3 ≤ N n) →
    ((∀ n, j n < j₀ n) ∨
      (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) →
    MapsTo s W (Ioo (5 / 2 : ℝ) (129 / 32)) →
    (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
    (∀ n k : ℕ, a + 1 ≤ k → k + 3 ≤ N n →
      ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y, ‖g n (enc (t, y))‖ ≤ 2) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    (∀ n, ∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y,
      let w := g n (enc (t, y))
      5 / 32 ≤ ‖(1 - global_q n t) • (η • w) + global_q n t • (1 : Quaternion ℝ)‖ ^ 2) →
    ∀ n z, z ∈ W → ‖g n (enc (π₀ n z))‖ ≤ 2 ∧
      5 / 32 ≤ ‖(1 - q n z) • (η • g n (enc (π₀ n z))) + q n z • (1 : Quaternion ℝ)‖ ^ 2 := by
  intro Y enc W π₀ g η a N j₀ len j s c ha hbase hlen hcase hs htime hslab θ global_q q hprotected
  have hj : ∀ n, a + 2 ≤ j n ∧ j n + 4 ≤ N n := by
    intro n
    refine ⟨ha n, ?_⟩
    have hb := hbase n
    have hl := hlen n
    rcases hcase with low | high
    · have h := low n
      omega
    · have h := (high n).2.1
      omega
  have hπ : ∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ) := by
    intro n z hz
    refine ⟨?_, mem_univ _⟩
    rw [htime n z hz]
    obtain ⟨hl, hu⟩ := hs hz
    exact ⟨by linarith, by linarith⟩
  have heq : ∀ n z, z ∈ W → global_q n (π₀ n z).1 = q n z :=
    fun n z hz => congrArg (global_q n) (htime n z hz)
  exact the_three_adjacent_slabs_give_both_bounds_on_every_actual_end_lift
    Y enc W π₀ g η a N j₀ len j s hj hπ hslab hprotected heq

private theorem checkedExpected :
  ∀ (Y : Type) (enc : ℝ × Y → E4) (W : Set E4) (π₀ : ℕ → E4 → ℝ × Y)
    (g : ℕ → E4 → Quaternion ℝ) (η : ℝ) (a : ℕ) (N j₀ len j : ℕ → ℕ) (s : E4 → ℝ) (c : ℕ → ℝ),
    (∀ n, a + 2 ≤ j n) →
    (∀ n, j₀ n = N n - len n - 3) →
    (∀ n, len n + 3 ≤ N n) →
    ((∀ n, j n < j₀ n) ∨
      (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) →
    MapsTo s W (Ioo (5 / 2 : ℝ) (129 / 32)) →
    (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
    (∀ n k : ℕ, a + 1 ≤ k → k + 3 ≤ N n →
      ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y, ‖g n (enc (t, y))‖ ≤ 2) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    (∀ n, ∀ t : ℝ, (a : ℝ) + 1 ≤ t → ∀ y : Y,
      let w := g n (enc (t, y))
      5 / 32 ≤ ‖(1 - global_q n t) • (η • w) + global_q n t • (1 : Quaternion ℝ)‖ ^ 2) →
    ∀ n z, z ∈ W → ‖g n (enc (π₀ n z))‖ ≤ 2 ∧
      5 / 32 ≤ ‖(1 - q n z) • (η • g n (enc (π₀ n z))) + q n z • (1 : Quaternion ℝ)‖ ^ 2 := the_slab_selection_carries_its_own_protected_bounds_along_every_late_chart

end KnotHolonomy.ProofExecution20261113.OriginalTheSlabSelectionCarriesItsOwnProtectedBoundsAlongEveryLateChart
