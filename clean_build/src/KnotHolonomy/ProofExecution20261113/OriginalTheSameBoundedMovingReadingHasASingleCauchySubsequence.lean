import KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open Set Filter Metric MeasureTheory
open scoped ContDiff _root_.Topology Classical
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
open private threeRows smallWindow from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMovingReadingHasASingleCauchySubsequence

/-- The order of the quaternion factors is fixed by the differential equation.
Only the two scalar norms in the last product are commuted. -/
private theorem affineGrowth {K : ℝ} (hk : 0 ≤ K)
    (b c r w : Quat) (hb : ‖b‖ ≤ K) (hc : ‖c‖ ≤ K) (hr : ‖r‖ ≤ K) :
    ‖r - b * w + w * c‖ ≤ 2 * K * (1 + ‖w‖) := by
  have hbw : ‖b * w‖ ≤ K * ‖w‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg w))
  have hwc : ‖w * c‖ ≤ K * ‖w‖ := by
    rw [mul_comm K]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg w))
  calc
    ‖r - b * w + w * c‖ ≤ ‖r - b * w‖ + ‖w * c‖ := norm_add_le _ _
    _ ≤ ‖r‖ + ‖b * w‖ + ‖w * c‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ K + K * ‖w‖ + K * ‖w‖ := add_le_add (add_le_add hr hbw) hwc
    _ ≤ 2 * K * (1 + ‖w‖) := by linarith

/-- The budget is taken on the closed ball used by the compactness argument.
There is no finiteness assumption on the measure of the original open set. -/
private theorem budgetOnBall
    {x : E4} {δ M : ℝ} {O : Set E4} {W : ℕ → E4 → Quat}
    (hsub : closedBall x δ ⊆ O)
    (hd : ∀ n, ContDiffOn ℝ 1 (W n) O)
    (hm : ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) :
    ∀ n, (∫ z in closedBall x δ, ‖W n z‖) ≤
      (volume (closedBall x δ)).toReal * M := by
  intro n
  have hk := isCompact_closedBall x δ
  have hconst : IntegrableOn (fun _ : E4 => M) (closedBall x δ) volume :=
    integrableOn_const hk.measure_lt_top.ne
  have hfun : IntegrableOn (fun z => ‖W n z‖) (closedBall x δ) volume :=
    ((hd n).continuousOn.mono hsub).norm.integrableOn_compact hk
  calc
    (∫ z in closedBall x δ, ‖W n z‖) ≤ ∫ _z in closedBall x δ, M :=
      setIntegral_mono_on hfun hconst measurableSet_closedBall
        (fun z hz => hm n z (hsub hz))
    _ = (volume (closedBall x δ)).toReal * M := by
      rw [setIntegral_const, measureReal_def, smul_eq_mul]

/-- Shrink once for the equation and all indices. The size condition concerns
the coefficients only, independently of the magnitude of the readings. -/
private theorem commonRadius
    {x : E4} {O : Set E4} (ho : O ∈ 𝓝 x)
    {B C R : Fin 4 → ℕ → E4 → Quat}
    {W : ℕ → E4 → Quat}
    (hB : ∀ i, StrongReadAt 3 x (B i))
    (hC : ∀ i, StrongReadAt 3 x (C i))
    (hR : ∀ i, StrongReadAt 3 x (R i))
    (he : ∀ᶠ z in 𝓝 x, ∀ n i,
      fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
        R i n z - B i n z * W n z + W n z * C i n z) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ 16 * δ * L ≤ 1 ∧ closedBall x δ ⊆ O ∧
      (∀ n (i : Fin 4), ∀ z ∈ closedBall x δ,
        ‖fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W n z‖)) ∧
      ∀ z ∈ closedBall x δ, ∀ n i,
        fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
          R i n z - B i n z * W n z + W n z * C i n z := by
  obtain ⟨K, hk, hrows⟩ := threeRows hB hC hR
  have hL : 0 ≤ 2 * K := by positivity
  obtain ⟨V, _, hVO, hV, r, hr, hsmall, hsub⟩ :=
    smallWindow ho _ (hrows.and he) (2 * K) hL
  have hrv : closedBall x r ⊆ V :=
    (closedBall_subset_closedBall (show r ≤ 4 * r by linarith)).trans hsub
  have hs : 16 * r * (2 * K) ≤ 1 := by
    linarith [mul_nonneg hr.le hL]
  refine ⟨r, 2 * K, hr, hL, hs, hrv.trans hVO, ?_, fun z hz => (hV z (hrv hz)).2⟩
  intro n i z hz
  obtain ⟨hbounds, heq⟩ := hV z (hrv hz)
  obtain ⟨_, _, _, hb, hc, ht⟩ := hbounds n i
  rw [heq n i]
  exact affineGrowth hk _ _ _ _ hb hc ht

/-- Select the subsequence from W alone. All four families of strong
readings are then restricted to precisely these indices. -/
theorem the_same_bounded_moving_reading_has_a_single_cauchy_subsequence :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C R : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (R j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = R i n z - B i n z * W n z + W n z * C i n z) →
    ∀ t : ℕ → ℝ, (∀ i, StrongReadAt 3 x (fun n z => t n • R i n z)) →
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x δ ⊆ O ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ z ∈ Metric.closedBall x δ, CauchySeq (fun n => W (σ n) z)) ∧
      (∃ A : ℝ, 0 ≤ A ∧
        (∀ n, ∀ z ∈ Metric.closedBall x δ, ‖W n z‖ ≤ A ∧ ‖fderiv ℝ (W n) z‖ ≤ A) ∧
        (∀ n, ∀ y ∈ Metric.closedBall x δ, ∀ z ∈ Metric.closedBall x δ,
          dist (W n y) (W n z) ≤ A * dist y z)) ∧
      (∀ i, StrongReadAt 3 x (fun n => B i (σ n))) ∧
      (∀ i, StrongReadAt 3 x (fun n => C i (σ n))) ∧
      (∀ i, StrongReadAt 3 x (fun n => R i (σ n))) ∧
      (∀ i, StrongReadAt 3 x (fun n z => t (σ n) • R i (σ n) z)) ∧
      ∀ z ∈ Metric.closedBall x δ, ∀ n i,
        d i (σ n) z = R i (σ n) z - B i (σ n) z * W (σ n) z + W (σ n) z * C i (σ n) z := by
  intro x _ O hO hx B C R W hB hC hR hd hbound d he t ht
  obtain ⟨M, hM, hm⟩ := hbound
  obtain ⟨δ, L, hδ, hL, hs, hsub, hgrowth, heq⟩ :=
    commonRadius (W := W) (hO.mem_nhds hx) hB hC hR he
  have hbudget := budgetOnBall hsub hd hm
  obtain ⟨A, hA, hb, hlip, σ, hσ, hcauchy⟩ :=
    the_four_first_rows_bound_the_same_quaternion_subsequence_on_one_closed_ball
      x δ L ((volume (closedBall x δ)).toReal * M)
      hδ hL (mul_nonneg ENNReal.toReal_nonneg hM) hs O hO hsub W hd hbudget hgrowth
  refine ⟨δ, hδ, hsub, σ, hσ, hcauchy, ⟨A, hA, hb, hlip⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => reindexRead (hB i) σ (Or.inr hσ.tendsto_atTop)
  · exact fun i => reindexRead (hC i) σ (Or.inr hσ.tendsto_atTop)
  · exact fun i => reindexRead (hR i) σ (Or.inr hσ.tendsto_atTop)
  · exact fun i => reindexRead (ht i) σ (Or.inr hσ.tendsto_atTop)
  · exact fun z hz n i => heq z hz (σ n) i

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
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = R i n z - B i n z * W n z + W n z * C i n z) →
    ∀ t : ℕ → ℝ, (∀ i, StrongReadAt 3 x (fun n z => t n • R i n z)) →
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x δ ⊆ O ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ z ∈ Metric.closedBall x δ, CauchySeq (fun n => W (σ n) z)) ∧
      (∃ A : ℝ, 0 ≤ A ∧
        (∀ n, ∀ z ∈ Metric.closedBall x δ, ‖W n z‖ ≤ A ∧ ‖fderiv ℝ (W n) z‖ ≤ A) ∧
        (∀ n, ∀ y ∈ Metric.closedBall x δ, ∀ z ∈ Metric.closedBall x δ,
          dist (W n y) (W n z) ≤ A * dist y z)) ∧
      (∀ i, StrongReadAt 3 x (fun n => B i (σ n))) ∧
      (∀ i, StrongReadAt 3 x (fun n => C i (σ n))) ∧
      (∀ i, StrongReadAt 3 x (fun n => R i (σ n))) ∧
      (∀ i, StrongReadAt 3 x (fun n z => t (σ n) • R i (σ n) z)) ∧
      ∀ z ∈ Metric.closedBall x δ, ∀ n i,
        d i (σ n) z = R i (σ n) z - B i (σ n) z * W (σ n) z + W (σ n) z * C i (σ n) z := the_same_bounded_moving_reading_has_a_single_cauchy_subsequence

end KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMovingReadingHasASingleCauchySubsequence
