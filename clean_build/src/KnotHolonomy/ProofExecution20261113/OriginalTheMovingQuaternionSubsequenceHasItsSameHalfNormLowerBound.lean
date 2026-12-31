import KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMovingQuaternionSubsequenceHasItsSameHalfNormLowerBound

/-- On the inner closed ball the energy threshold ensures a uniform
lower bound along a tail of the very same Cauchy subsequence. -/
theorem the_moving_quaternion_subsequence_has_its_same_half_norm_lower_bound :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    ∀ O : Set E4, IsOpen O →
    let K := Metric.closedBall x r
    K ⊆ O →
    ∀ W : ℕ → E4 → Quat,
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∀ n, (∫ z in K, ‖W n z‖) ≤ A) →
    (∀ n (i : Fin 4), ∀ z ∈ K,
      ‖fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W n z‖)) →
    ∀ w g Y : ℕ → E4 → Quat,
    let ν := volume.restrict (Metric.ball x r)
    (∀ n, AEStronglyMeasurable (fun z => (Y n z)⁻¹) ν ∧
      (∀ᵐ z ∂ν, ‖Y n z‖ = 1) ∧
      (∀ᵐ z ∂ν, W n z = w n z * (Y n z)⁻¹) ∧
      (∀ᵐ z ∂ν, ‖g n z‖ = 1) ∧ MemLp (w n - g n) 2 ν) →
    Tendsto (fun n => (eLpNorm (w n - g n) 2 ν).toReal) atTop (𝓝 0) →
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ z ∈ K, ‖W (t n) z‖ ≤ C ∧ ‖fderiv ℝ (W (t n)) z‖ ≤ C) ∧
      (∀ z ∈ K, CauchySeq (fun n => W (t n) z)) ∧
      ∀ n, ∀ z ∈ Metric.closedBall x (r / 2), 1 / 2 ≤ ‖W (t n) z‖ := by
  intro x r L A hr hL hA hsmall O hO K hKO W hd hbudget hrows w g Y ν hdata htend
  obtain ⟨C, hC, hb, _, t, ht, hc⟩ :=
    the_four_first_rows_bound_the_same_quaternion_subsequence_on_one_closed_ball
      x r L A hr hL hA hsmall O hO hKO W hd hbudget hrows
  let U := Metric.ball x r
  let J := Metric.closedBall x (r / 2)
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hUO : U ⊆ O := hUK.trans hKO
  have hJU : J ⊆ U := Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨_ρ, _ψ, _, _, _, δ, hδ, hnormalize⟩ :=
    the_physical_energy_bounds_the_normalized_gauge_in_every_moving_window
      U J Metric.isOpen_ball (convex_ball x r) (isCompact_closedBall x (r / 2))
      hJU volume C hC
  have hsmallTail : ∀ᶠ n in atTop,
      (eLpNorm (w (t n) - g (t n)) 2 ν).toReal < δ :=
    (htend.comp ht.tendsto_atTop).eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmallTail
  let s := fun n : ℕ => n + N
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨t ∘ s, ht.comp hs, C, hC, fun n => hb (t (s n)), ?_, ?_⟩
  · intro z hz
    exact (hc z hz).comp_tendsto hs.tendsto_atTop
  · intro n z hz
    let k := t (s n)
    have henergy : (eLpNorm (w k - g k) 2 ν).toReal < δ :=
      hN (s n) (Nat.le_add_left N n)
    obtain ⟨hmeas, hunit, hW, hg, hmem⟩ := hdata k
    have hdiff : ContDiffOn ℝ 1 (W k) U := (hd k).mono hUO
    have hbound : ∀ y ∈ U, ‖fderiv ℝ (W k) y‖ ≤ C :=
      fun y hy => (hb k y (hUK hy)).2
    have hpoint := hnormalize (w k) (g k) (Y k) (W k)
      hmeas hunit hW hg hmem henergy hdiff hbound
    exact (hpoint.1 z hz).2.1

private theorem checkedExpected :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    ∀ O : Set E4, IsOpen O →
    let K := Metric.closedBall x r
    K ⊆ O →
    ∀ W : ℕ → E4 → Quat,
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∀ n, (∫ z in K, ‖W n z‖) ≤ A) →
    (∀ n (i : Fin 4), ∀ z ∈ K,
      ‖fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W n z‖)) →
    ∀ w g Y : ℕ → E4 → Quat,
    let ν := volume.restrict (Metric.ball x r)
    (∀ n, AEStronglyMeasurable (fun z => (Y n z)⁻¹) ν ∧
      (∀ᵐ z ∂ν, ‖Y n z‖ = 1) ∧
      (∀ᵐ z ∂ν, W n z = w n z * (Y n z)⁻¹) ∧
      (∀ᵐ z ∂ν, ‖g n z‖ = 1) ∧ MemLp (w n - g n) 2 ν) →
    Tendsto (fun n => (eLpNorm (w n - g n) 2 ν).toReal) atTop (𝓝 0) →
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ z ∈ K, ‖W (t n) z‖ ≤ C ∧ ‖fderiv ℝ (W (t n)) z‖ ≤ C) ∧
      (∀ z ∈ K, CauchySeq (fun n => W (t n) z)) ∧
      ∀ n, ∀ z ∈ Metric.closedBall x (r / 2), 1 / 2 ≤ ‖W (t n) z‖ := the_moving_quaternion_subsequence_has_its_same_half_norm_lower_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheMovingQuaternionSubsequenceHasItsSameHalfNormLowerBound
