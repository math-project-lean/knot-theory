import KnotHolonomy.ProofExecution20261113.OriginalEveryStrongSubsequenceSuppliesOneEventualPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneMovingUnitFixesBothPhysicalRampSigns

noncomputable section
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.ProofExecution20261113.OriginalEveryStrongSubsequenceSuppliesOneEventualPhysicalWindow
open KnotHolonomy.ProofExecution20261113.OriginalOneMovingUnitFixesBothPhysicalRampSigns

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongMovingRowsAlreadyFixBothSignsForEveryUnit

theorem strong_moving_rows_already_fix_both_signs_for_every_unit :
    ∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, MetricSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ w : ∀ e, ℕ → ℕ → X e → Quat,
    (∀ e : Bool,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re) ∧
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p : Y e,
      (∀ s : ℕ → ℕ, StrictMono s →
        ∃ (v : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
          (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat),
          StrictMono v ∧ IsOpen O ∧ c ∈ O ∧
          (∀ i, StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • T i n z) ∧
            StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • A i n z)) ∧
          (∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
            ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
              fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i n z - B i z * W n z + W n z * (B i z + A i n z)) ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ U : Set (Y e), IsOpen U ∧ p ∈ U ∧
            ∀ᶠ n in atTop, ∀ x : X e, ι e x ∈ U →
              ∃ z ∈ Metric.closedBall c ρ, (w e (s (v n)) (d (s (v n))) x).re = (W n z).re))) ∧
    (∀ᶠ n in atTop, ∀ d : ℕ, d < L n → ∀ x : X e,
      1 / 2 ≤ ‖w e n d x‖ ∧ ‖w e n d x‖ ≤ 2)) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro X Y _ _ _ _ ι hi L hL hlim w hends
  refine one_moving_unit_fixes_both_physical_ramp_signs X Y ι hi L hL hlim w ?_
  intro e
  obtain ⟨hadj, hread, hnorm⟩ := hends e
  refine ⟨hadj, ?_, hnorm⟩
  intro d hd p
  exact every_strong_subsequence_supplies_one_eventual_physical_window
    (X e) (Y e) (ι e) L (fun n x => (w e n (d n) x).re) p (hread d hd p)

private theorem checkedExpected :
  ∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, MetricSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ w : ∀ e, ℕ → ℕ → X e → Quat,
    (∀ e : Bool,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re) ∧
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p : Y e,
      (∀ s : ℕ → ℕ, StrictMono s →
        ∃ (v : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
          (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat),
          StrictMono v ∧ IsOpen O ∧ c ∈ O ∧
          (∀ i, StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • T i n z) ∧
            StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • A i n z)) ∧
          (∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
            ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
              fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i n z - B i z * W n z + W n z * (B i z + A i n z)) ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ U : Set (Y e), IsOpen U ∧ p ∈ U ∧
            ∀ᶠ n in atTop, ∀ x : X e, ι e x ∈ U →
              ∃ z ∈ Metric.closedBall c ρ, (w e (s (v n)) (d (s (v n))) x).re = (W n z).re))) ∧
    (∀ᶠ n in atTop, ∀ d : ℕ, d < L n → ∀ x : X e,
      1 / 2 ≤ ‖w e n d x‖ ∧ ‖w e n d x‖ ≤ 2)) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := strong_moving_rows_already_fix_both_signs_for_every_unit

end KnotHolonomy.ProofExecution20261113.OriginalStrongMovingRowsAlreadyFixBothSignsForEveryUnit
