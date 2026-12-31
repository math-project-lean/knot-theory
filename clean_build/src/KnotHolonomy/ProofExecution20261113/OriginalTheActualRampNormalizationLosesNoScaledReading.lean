import KnotHolonomy.ProofExecution20261113.OriginalOneRampedQuaternionHasBothTrueResidualScales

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
open scoped _root_.Topology ContDiff InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "H₄" => Quaternion ℝ

open OriginalOneRampedQuaternionHasBothTrueResidualScales
open OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRampNormalizationLosesNoScaledReading

private theorem rampPositive
    {x : D₄} (V : ℕ → D₄ → H₄)
    (h : ∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖V n z‖ := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  filter_upwards [h] with z hz
  intro n
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (norm_nonneg (V n z))).mp
  exact le_trans (by norm_num : (1 / 3 : ℝ) ^ 2 ≤ 5 / 32) (hz n)

theorem the_actual_ramp_normalization_loses_no_scaled_reading :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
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
    ∀ (L : ℕ → ℝ) (X : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (q : ℕ → EuclideanSpace ℝ (Fin 4) → ℝ),
    (∀ i, StrongReadAt 3 x (X i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • X i n z)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • T i n z)) →
    (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) →
    (∀ n, ContDiffOn ℝ 1 (q n) O) →
    (∀ n, ∀ z ∈ O, q n z ∈ Icc 0 1) →
    (∀ z ∈ O, CauchySeq (fun n => q n z)) →
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    StrongReadAt 3 x q →
    (∀ i, StrongReadAt 3 x (dq i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n * dq i n z)) →
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) →
    let l := fun n z => ‖V n z‖⁻¹
    let P := fun n z => l n z • V n z
    let α := fun i n z =>
      -((l n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    StrongWithRowsAt 3 x P ∧
    (∀ i, StrongReadAt 3 x (α i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => L n • α i n z) := by
  intro x hx O hO hxO B C T W hB hC hT hW hbound hpoint d heq L X q hX hLX hLT
    hCX hq hunit hqpoint dq hqr hdq hLdq V R hmin l P α
  obtain ⟨hV, hVbound, hVpoint, hVe, hR, hLR⟩ :=
    one_ramped_quaternion_has_both_true_residual_scales
      x hx O hO hxO B C T W hB hC hT hW hbound hpoint heq L X q hX hLX hLT
      hCX hq hunit hqpoint hqr hdq hLdq
  exact the_same_normalized_gauge_carries_both_residual_scales
    x hx O hO hxO B C R V hB hC hR hV hVbound hVpoint hVe (rampPositive V hmin) L hLR

private theorem checkedExpected :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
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
    ∀ (L : ℕ → ℝ) (X : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (q : ℕ → EuclideanSpace ℝ (Fin 4) → ℝ),
    (∀ i, StrongReadAt 3 x (X i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • X i n z)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • T i n z)) →
    (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) →
    (∀ n, ContDiffOn ℝ 1 (q n) O) →
    (∀ n, ∀ z ∈ O, q n z ∈ Icc 0 1) →
    (∀ z ∈ O, CauchySeq (fun n => q n z)) →
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    StrongReadAt 3 x q →
    (∀ i, StrongReadAt 3 x (dq i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n * dq i n z)) →
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) →
    let l := fun n z => ‖V n z‖⁻¹
    let P := fun n z => l n z • V n z
    let α := fun i n z =>
      -((l n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    StrongWithRowsAt 3 x P ∧
    (∀ i, StrongReadAt 3 x (α i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => L n • α i n z) := the_actual_ramp_normalization_loses_no_scaled_reading

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRampNormalizationLosesNoScaledReading
