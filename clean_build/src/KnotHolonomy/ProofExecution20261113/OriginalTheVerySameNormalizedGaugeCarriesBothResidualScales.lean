import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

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

open OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales

open private signedResidualReading from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

private theorem transverseScale (r : ℝ) (p s : H₄) :
    r • s - ⟪p, r • s⟫_ℝ • p = r • (s - ⟪p, s⟫_ℝ • p) := by
  rw [real_inner_smul_right, smul_sub, mul_smul]

private theorem signedScale (r l : ℝ) (p s : H₄) :
    -((l • (r • s - ⟪p, r • s⟫_ℝ • p)) * star p) =
      r • (-((l • (s - ⟪p, s⟫_ℝ • p)) * star p)) := by
  rw [transverseScale, smul_comm l r, smul_mul_assoc, smul_neg]

private theorem scaledReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {L : ℕ → D₄ → ℝ} {P : ℕ → D₄ → H₄}
    (hl : StrongWithRowsAt 3 x L) (hp : StrongWithRowsAt 3 x P)
    (S : ℕ → D₄ → H₄) (w : ℕ → ℝ)
    (hs : StrongReadAt 3 x (fun n z => w n • S n z)) :
    StrongReadAt 3 x (fun n z =>
      w n • (-((L n z • (S n z - ⟪P n z, S n z⟫_ℝ • P n z)) * star (P n z)))) := by
  have hr := signedResidualReading hx hl hp (fun n z => w n • S n z) hs
  obtain ⟨congrRead, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  exact congrRead _ _ hr (Eventually.of_forall fun z n =>
    signedScale (w n) (L n z) (P n z) (S n z))

theorem the_same_normalized_gauge_carries_both_residual_scales :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C R : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (R j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = R i n z - B i n z * W n z + W n z * C i n z) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖W n z‖) →
    ∀ w : ℕ → ℝ, (∀ i, StrongReadAt 3 x (fun n z => w n • R i n z)) →
    let L := fun n z => ‖W n z‖⁻¹
    let P := fun n z => L n z • W n z
    let α := fun i n z =>
      -((L n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    StrongWithRowsAt 3 x P ∧
    (∀ i, StrongReadAt 3 x (α i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => w n • α i n z) := by
  intro x hx O hO hxO B C R W hB hC hR hW hbound hpoint d heq hpos w hs L P α
  obtain ⟨_, hl, hp, hr⟩ :=
    the_same_gauge_and_its_normalization_gain_one_order_from_the_actual_residual
      x hx O hO hxO B C R W hB hC hR hW hbound hpoint heq hpos
  refine ⟨hp, hr, ?_⟩
  intro i
  exact scaledReading hx hl hp (R i) w (hs i)

private theorem checkedExpected :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C R : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (R j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = R i n z - B i n z * W n z + W n z * C i n z) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖W n z‖) →
    ∀ w : ℕ → ℝ, (∀ i, StrongReadAt 3 x (fun n z => w n • R i n z)) →
    let L := fun n z => ‖W n z‖⁻¹
    let P := fun n z => L n z • W n z
    let α := fun i n z =>
      -((L n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    StrongWithRowsAt 3 x P ∧
    (∀ i, StrongReadAt 3 x (α i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => w n • α i n z) := the_same_normalized_gauge_carries_both_residual_scales

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales
