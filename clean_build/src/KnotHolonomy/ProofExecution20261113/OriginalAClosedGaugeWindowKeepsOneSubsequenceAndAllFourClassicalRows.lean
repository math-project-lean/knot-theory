import KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget
import KnotHolonomy.ProofExecution20261113.OriginalTheMovingQuaternionSubsequenceHasItsSameHalfNormLowerBound

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget
  (the_off_axis_test_and_the_unit_comparison_give_the_same_interior_budget)
open OriginalTheMovingQuaternionSubsequenceHasItsSameHalfNormLowerBound
  (the_moving_quaternion_subsequence_has_its_same_half_norm_lower_bound)

namespace KnotHolonomy.ProofExecution20261113.OriginalAClosedGaugeWindowKeepsOneSubsequenceAndAllFourClassicalRows

/-- Take the same subsequence in every column. No further change of representatives
is needed when passing to the open half ball. -/
theorem a_closed_gauge_window_keeps_one_subsequence_and_all_four_classical_rows :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
  ∀ (U : Set E4), IsOpen U → U ⊆ Ball →
    ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 256 * r * L ≤ 1 →
      Metric.closedBall x (4 * r) ⊆ U →
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ n i, ContinuousOn (B i n) U ∧ ContinuousOn (C i n) U ∧ ContinuousOn (T i n) U) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
          ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ P : ℕ → E4 → Quaternion ℝ,
          let V := Metric.ball x (r / 2)
          (∀ n, P n =ᵐ[volume.restrict V] W (t n) ∧ ContDiffOn ℝ 1 (P n) V ∧
            ∀ i z, z ∈ V → fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i (t n) z - B i (t n) z * P n z + P n z * C i (t n) z) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ V, ‖P n z‖ ≤ M) ∧
          (∀ z ∈ V, CauchySeq (fun n => P n z)) ∧
          (∀ n, ∀ z ∈ V, 1 / 2 ≤ ‖P n z‖) := by
  intro split Z U hU hUB x r L hr hL hsmall hclosed O ν B C T W b hc hb hw hlim d D htest
  obtain ⟨P, hP, ⟨A, hA, hint⟩, hder, hcmp, hconv⟩ :=
    the_off_axis_test_and_the_unit_comparison_give_the_same_interior_budget
      split U hU hUB x r L hr hL hsmall hclosed B C T W b hc hb hw hlim htest
  let V := Metric.ball x (2 * r)
  let K := Metric.closedBall x r
  let μ := (volume : Measure E4).restrict (Metric.ball x r)
  have hKV : K ⊆ V := Metric.closedBall_subset_ball (by linarith only [hr])
  have hs : 16 * r * (2 * L) ≤ 1 := by linarith only [hsmall]
  let Y := fun (_ : ℕ) (_ : E4) => (1 : Quaternion ℝ)
  have hdata (n : ℕ) :
      AEStronglyMeasurable (fun z => (Y n z)⁻¹) μ ∧
      (∀ᵐ z ∂μ, ‖Y n z‖ = 1) ∧
      (∀ᵐ z ∂μ, P n z = P n z * (Y n z)⁻¹) ∧
      (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (P n - b n) 2 μ := by
    refine ⟨?_, ?_, ?_, hcmp n⟩
    · change AEStronglyMeasurable (fun _ : E4 => (1 : Quaternion ℝ)⁻¹) μ
      exact aestronglyMeasurable_const (b := (1 : Quaternion ℝ)⁻¹)
    · exact Eventually.of_forall fun _ => norm_one
    · exact Eventually.of_forall fun _ => by simp [Y]
  obtain ⟨t, ht, M, hM, hmax, hCauchy, hlower⟩ :=
    the_moving_quaternion_subsequence_has_its_same_half_norm_lower_bound
      x r (2 * L) A hr (by positivity) hA hs V Metric.isOpen_ball hKV P
      (fun n => (hP n).2.1) hint hder P b Y hdata hconv
  refine ⟨t, ht, fun n => P (t n), ?_⟩
  let J := Metric.ball x (r / 2)
  have hJK : J ⊆ K :=
    (Metric.ball_subset_ball (half_lt_self hr).le).trans Metric.ball_subset_closedBall
  have hJV := hJK.trans hKV
  refine ⟨?_, ⟨M, hM, ?_⟩, ?_, ?_⟩
  · intro n
    obtain ⟨he, hp, hd⟩ := hP (t n)
    exact ⟨he.filter_mono (ae_mono (Measure.restrict_mono hJV le_rfl)),
      hp.mono hJV, fun i z hz => hd i z (hJV hz)⟩
  · exact fun n z hz => (hmax n z (hJK hz)).1
  · exact fun z hz => hCauchy z (hJK hz)
  · exact fun n z hz => hlower n z (Metric.ball_subset_closedBall hz)

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
  ∀ (U : Set E4), IsOpen U → U ⊆ Ball →
    ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 256 * r * L ≤ 1 →
      Metric.closedBall x (4 * r) ⊆ U →
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ n i, ContinuousOn (B i n) U ∧ ContinuousOn (C i n) U ∧ ContinuousOn (T i n) U) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
          ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ P : ℕ → E4 → Quaternion ℝ,
          let V := Metric.ball x (r / 2)
          (∀ n, P n =ᵐ[volume.restrict V] W (t n) ∧ ContDiffOn ℝ 1 (P n) V ∧
            ∀ i z, z ∈ V → fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i (t n) z - B i (t n) z * P n z + P n z * C i (t n) z) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ V, ‖P n z‖ ≤ M) ∧
          (∀ z ∈ V, CauchySeq (fun n => P n z)) ∧
          (∀ n, ∀ z ∈ V, 1 / 2 ≤ ‖P n z‖) := a_closed_gauge_window_keeps_one_subsequence_and_all_four_classical_rows

end KnotHolonomy.ProofExecution20261113.OriginalAClosedGaugeWindowKeepsOneSubsequenceAndAllFourClassicalRows
