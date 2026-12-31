import KnotHolonomy.ProofExecution20261113.OriginalOneFailingUnitControlsTheWholeConnectedChainOfReadings
import KnotHolonomy.ProofExecution20261113.OriginalOneRealSignKeepsTheWholeRampAwayFromZero
import KnotHolonomy.ProofExecution20261113.OriginalBothTriangularEndsHaveConstantSignsOnOneCofinalSubsequence

noncomputable section
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalOneFailingUnitControlsTheWholeConnectedChainOfReadings

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMovingUnitFixesBothPhysicalRampSigns

open private signed_norm ramp_floor ramp_ceiling from
  KnotHolonomy.ProofExecution20261113.OriginalOneRealSignKeepsTheWholeRampAwayFromZero
open private fixed_signs from
  KnotHolonomy.ProofExecution20261113.OriginalBothTriangularEndsHaveConstantSignsOnOneCofinalSubsequence

private lemma extend_signs (P : ℕ → ℝ → Prop)
    (h : ∀ᶠ n in atTop, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ P n s) :
    ∃ s : ℕ → ℝ, (∀ n, s n = 1 ∨ s n = -1) ∧ ∀ᶠ n in atTop, P n (s n) := by
  let G := fun n => ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ P n s
  have ht (n : ℕ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (G n → P n s) := by
    by_cases hn : G n
    · obtain ⟨s, hs, hp⟩ := hn
      exact ⟨s, hs, fun _ => hp⟩
    · exact ⟨1, Or.inl rfl, fun hg => (hn hg).elim⟩
  choose s hs hp using ht
  exact ⟨s, hs, h.mono fun n hn => hp n hn⟩

theorem one_moving_unit_fixes_both_physical_ramp_signs :
    ∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, TopologicalSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ w : ∀ e, ℕ → ℕ → X e → Quat,
    (∀ e : Bool,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re) ∧
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p : Y e,
      ∃ U : Set (Y e), IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X e, ι e x ∈ U → ∃ z ∈ Metric.closedBall c ρ,
          (w e n (d n) x).re = (W z).re)) ∧
    (∀ᶠ n in atTop, ∀ d : ℕ, d < L n → ∀ x : X e,
      1 / 2 ≤ ‖w e n d x‖ ∧ ‖w e n d x‖ ≤ 2)) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro X Y _ _ _ _ ι hi L hL hlim w hends
  let P := fun (e : Bool) (n : ℕ) (s : ℝ) =>
    ∀ d : ℕ, d < L n → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
      let V : Quat := (1 - q) • (s • w e n d x) + q • (1 : Quat)
      5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2
  apply fixed_signs P
  intro e
  obtain ⟨hadj, hcharts, hnorm⟩ := hends e
  have hchain := one_failing_unit_controls_the_whole_connected_chain_of_readings
    (X e) (Y e) (ι e) (hi e) L hL hlim (w e) hadj hcharts
  apply extend_signs (P e)
  filter_upwards [hchain, hnorm] with n hn hb
  obtain ⟨s, hs, hre⟩ := hn.2
  refine ⟨s, hs, ?_⟩
  intro d hd x q hq
  have hbounds : 1 / 2 ≤ ‖s • w e n d x‖ ∧ ‖s • w e n d x‖ ≤ 2 := by
    rw [signed_norm hs (w e n d x)]
    exact hb d hd x
  exact ⟨ramp_floor (s • w e n d x) (hre d hd x) hbounds.1 hq,
    ramp_ceiling (s • w e n d x) hbounds.2 hq⟩

private theorem checkedExpected :
  ∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, TopologicalSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ w : ∀ e, ℕ → ℕ → X e → Quat,
    (∀ e : Bool,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re) ∧
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p : Y e,
      ∃ U : Set (Y e), IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X e, ι e x ∈ U → ∃ z ∈ Metric.closedBall c ρ,
          (w e n (d n) x).re = (W z).re)) ∧
    (∀ᶠ n in atTop, ∀ d : ℕ, d < L n → ∀ x : X e,
      1 / 2 ≤ ‖w e n d x‖ ∧ ‖w e n d x‖ ≤ 2)) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := one_moving_unit_fixes_both_physical_ramp_signs

end KnotHolonomy.ProofExecution20261113.OriginalOneMovingUnitFixesBothPhysicalRampSigns
