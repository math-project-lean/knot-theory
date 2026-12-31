import KnotHolonomy.ProofExecution20261113.OriginalOneRampSubsequenceWorksForEveryActualLift
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRampNormalizationLosesNoScaledReading
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 810000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
open OriginalOneRampSubsequenceWorksForEveryActualLift
open OriginalTheActualRampNormalizationLosesNoScaledReading
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSingleLastRampAlreadyCarriesBothNormalizedStrongRows

theorem the_single_last_ramp_already_carries_both_normalized_strong_rows :
  ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n) → Tendsto L atTop atTop →
    ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ (B C T : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (T j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = T i n z - B i n z * W n z + W n z * C i n z) →
    ∀ X : Fin 4 → ℕ → E₄ → Quaternion ℝ,
    (∀ i, StrongReadAt 3 x (X i)) →
    (∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) • X i n z)) →
    (∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) • T i n z)) →
    (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) →
    let l := fun n z => ‖V n z‖⁻¹
    let P := fun n z => l n z • V n z
    let α := fun i n z =>
      -((l n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    StrongWithRowsAt 3 x (P ∘ φ) ∧
    (∀ i, StrongReadAt 3 x (α i ∘ φ)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L (φ n) : ℝ) • α i (φ n) z) := by
  intro j₀ L j hL hj htop x hx O hO hxO s hs hsO
    B C T W hB hC hT hW hbound hpoint d heq X hX hLX hLT hCX
    θ global_q q dq V R hmin l P α
  obtain ⟨φ, hφ, hcut⟩ :=
    one_ramp_subsequence_works_for_every_actual_lift j₀ L j hL hj htop
  obtain ⟨hq, hunit, hqpoint, hqr, hdq, hLdq⟩ := hcut x hx O hO hxO s hs hsO
  refine ⟨φ, hφ, ?_⟩
  -- Pull back the input fields, including the products with the original length.
  let B' := fun i => B i ∘ φ
  let C' := fun i => C i ∘ φ
  let T' := fun i => T i ∘ φ
  let X' := fun i => X i ∘ φ
  let W' := W ∘ φ
  let L' := fun n => (L (φ n) : ℝ)
  have ht := hφ.tendsto_atTop
  have hB' (i : Fin 4) : StrongReadAt 3 x (B' i) :=
    reindexRead (hB i) φ (Or.inr ht)
  have hC' (i : Fin 4) : StrongReadAt 3 x (C' i) :=
    reindexRead (hC i) φ (Or.inr ht)
  have hT' (i : Fin 4) : StrongReadAt 3 x (T' i) :=
    reindexRead (hT i) φ (Or.inr ht)
  have hX' (i : Fin 4) : StrongReadAt 3 x (X' i) :=
    reindexRead (hX i) φ (Or.inr ht)
  have hLX' (i : Fin 4) : StrongReadAt 3 x (fun n z => L' n • X' i n z) :=
    reindexRead (hLX i) φ (Or.inr ht)
  have hLT' (i : Fin 4) : StrongReadAt 3 x (fun n z => L' n • T' i n z) :=
    reindexRead (hLT i) φ (Or.inr ht)
  have hW' (n : ℕ) : ContDiffOn ℝ 1 (W' n) O := hW (φ n)
  have hb' : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W' n z‖ ≤ M := by
    obtain ⟨M, hM, hb⟩ := hbound
    exact ⟨M, hM, fun n => hb (φ n)⟩
  have hp' : ∀ z ∈ O, CauchySeq (fun n => W' n z) :=
    fun z hz => (hpoint z hz).comp_tendsto ht
  have heq' : ∀ᶠ z in 𝓝 x, ∀ n i,
      d i (φ n) z = T' i n z - B' i n z * W' n z + W' n z * C' i n z := by
    filter_upwards [heq] with z hz
    exact fun n => hz (φ n)
  have hCX' : ∀ᶠ z in 𝓝 x, ∀ n i, C' i n z = B' i n z + X' i n z := by
    filter_upwards [hCX] with z hz
    exact fun n => hz (φ n)
  have hmin' : ∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V (φ n) z‖ ^ 2 := by
    filter_upwards [hmin] with z hz
    exact fun n => hz (φ n)
  -- Reindexing commutes definitionally with the spatial derivative and normalization.
  exact the_actual_ramp_normalization_loses_no_scaled_reading
    x hx O hO hxO B' C' T' W' hB' hC' hT' hW' hb' hp' heq'
    L' X' (q ∘ φ) hX' hLX' hLT' hCX' hq hunit hqpoint hqr hdq hLdq hmin'

private theorem checkedExpected :
  ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n) → Tendsto L atTop atTop →
    ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ (B C T : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (T j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = T i n z - B i n z * W n z + W n z * C i n z) →
    ∀ X : Fin 4 → ℕ → E₄ → Quaternion ℝ,
    (∀ i, StrongReadAt 3 x (X i)) →
    (∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) • X i n z)) →
    (∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) • T i n z)) →
    (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) →
    let l := fun n z => ‖V n z‖⁻¹
    let P := fun n z => l n z • V n z
    let α := fun i n z =>
      -((l n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    StrongWithRowsAt 3 x (P ∘ φ) ∧
    (∀ i, StrongReadAt 3 x (α i ∘ φ)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L (φ n) : ℝ) • α i (φ n) z) := the_single_last_ramp_already_carries_both_normalized_strong_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheSingleLastRampAlreadyCarriesBothNormalizedStrongRows
