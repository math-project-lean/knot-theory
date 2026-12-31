import KnotHolonomy.ProofExecution20261113.OriginalACommonPositiveKernelBoundsTheSquareAndTheActualQuaternion
import KnotHolonomy.ProofExecution20261113.OriginalACommonMollifierCarriesTheSquareAndTheQuaternion
import Mathlib.Analysis.Quaternion

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal Convolution
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalACommonMollifierCarriesTheSquareAndTheQuaternion
  (a_common_mollifier_carries_the_square_and_the_quaternion)
open OriginalACommonPositiveKernelBoundsTheSquareAndTheActualQuaternion
  (a_common_positive_kernel_bounds_the_square_and_the_actual_quaternion)

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalKernelGivesBothSmoothRowsOnOneInteriorBall

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private lemma scaled_derivative_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d B : ℝ} (hd : 1 / 2 ≤ d ∧ d ≤ 1) {a b : E}
    (heq : a = d • b) (hb : ‖b‖ ≤ B) : ‖a‖ ≤ B := by
  have hd₀ : 0 ≤ d := le_trans (by norm_num) hd.1
  rw [heq, norm_smul_of_nonneg hd₀]
  exact (mul_le_of_le_one_left (norm_nonneg b) hd.2).trans hb

theorem the_physical_kernel_gives_both_smooth_rows_on_one_interior_ball :
∀ (x : E4) (r : ℝ), 0 < r → Metric.closedBall x (2 * r) ⊆ Ball →
  ∀ L : ℝ, 0 ≤ L →
  ∀ (F : E4 → ℝ) (G : Fin 4 → E4 → ℝ) (v : E4 → Quaternion ℝ)
    (w : Fin 4 → E4 → Quaternion ℝ),
    Integrable F μ → (∀ i, Integrable (G i) μ ∧ weakSixDirection F (G i) i) →
    MemLp v 2 μ → (∀ i, MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i) →
    (∀ᵐ y ∂μ, 0 ≤ F y) →
    (∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
      ‖v y‖ ≤ 1 + F y ∧ ∀ i, ‖w i y‖ ≤ L * (1 + F y) ∧ ‖G i y‖ ≤ L * (1 + F y)) →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ (h : ℕ → E4 → ℝ) (u : ℕ → E4 → Quaternion ℝ),
      (∀ n, ContDiff ℝ ∞ (h n) ∧ HasCompactSupport (h n) ∧ ContDiff ℝ ∞ (u n) ∧
        (∫ z, ‖h n z‖) ≤ A ∧ ∀ z ∈ Metric.closedBall x r, 0 ≤ h n z ∧
          ‖u n z‖ ≤ 1 + h n z ∧ ∀ i, ‖D (h n) i z‖ ≤ L * (1 + h n z) ∧
            ‖D (u n) i z‖ ≤ L * (1 + h n z)) ∧
      Tendsto (fun n => eLpNorm (fun z => u n z - v z) 2 μ) atTop (𝓝 0) := by
  intro x r hr hsub L hL F G v w hF hG hv hw hpos hbound
  obtain ⟨d, η, A, hA, hd, _, hδ, hη, hscalar, hquat⟩ :=
    a_common_mollifier_carries_the_square_and_the_quaternion (r / 3) (by positivity)
  have hrows := hscalar F G hF hG
  obtain ⟨hu, hconv, _⟩ := hquat (E := Quaternion ℝ) v w hv hw
  let h : ℕ → E4 → ℝ := fun n z =>
    ∫ y, η n (z - y) • Ball.indicator F (d n • y)
  let u : ℕ → E4 → Quaternion ℝ := fun n z =>
    ∫ y, η n (z - y) • Ball.indicator v (d n • y)
  have hmass : 0 ≤ A * ∫ y, ‖F y‖ ∂μ :=
    mul_nonneg hA (integral_nonneg fun y => norm_nonneg (F y))
  refine ⟨_, hmass, h, u, ?_, hconv⟩
  intro n
  obtain ⟨hsm, hcp, hD, hm⟩ := hrows n
  obtain ⟨husm, _, huD⟩ := hu n
  refine ⟨hsm, hcp, husm, hm, ?_⟩
  intro z hz
  have hzB : z ∈ Ball := by
    apply hsub
    exact Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r) hz
  obtain ⟨hetasm, hetacp, hetapos, hetaone, hetasupp⟩ := hη n
  obtain ⟨hh, hall⟩ :=
    a_common_positive_kernel_bounds_the_square_and_the_actual_quaternion
      x r (d n) hr hsub (hd n).1 (hd n).2 (hδ n)
      (η n) hetasm hetacp hetapos hetaone hetasupp F hF hpos z hz
  refine ⟨hh, ?_, ?_⟩
  · have hvloc : ∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
        ‖v y‖ ≤ 1 * (1 + F y) := by
      filter_upwards [hbound] with y hy
      rw [one_mul]
      exact hy.1
    have huval := hall (Quaternion ℝ) v (hv.integrable (by norm_num)) 1 zero_le_one hvloc
    rw [one_mul] at huval
    exact huval
  · intro i
    have hGloc : ∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
        ‖G i y‖ ≤ L * (1 + F y) :=
      hbound.mono fun _ hy => (hy.2 i).2
    have hwloc : ∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
        ‖w i y‖ ≤ L * (1 + F y) :=
      hbound.mono fun _ hy => (hy.2 i).1
    have hGavg := hall ℝ (G i) (hG i).1 L hL hGloc
    have hwavg := hall (Quaternion ℝ) (w i) ((hw i).1.integrable (by norm_num)) L hL hwloc
    exact ⟨scaled_derivative_bound (hd n) (hD z hzB i) hGavg,
      scaled_derivative_bound (hd n) (huD z hzB i) hwavg⟩

private theorem checkedExpected :
  ∀ (x : E4) (r : ℝ), 0 < r → Metric.closedBall x (2 * r) ⊆ Ball →
  ∀ L : ℝ, 0 ≤ L →
  ∀ (F : E4 → ℝ) (G : Fin 4 → E4 → ℝ) (v : E4 → Quaternion ℝ)
    (w : Fin 4 → E4 → Quaternion ℝ),
    Integrable F μ → (∀ i, Integrable (G i) μ ∧ weakSixDirection F (G i) i) →
    MemLp v 2 μ → (∀ i, MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i) →
    (∀ᵐ y ∂μ, 0 ≤ F y) →
    (∀ᵐ y ∂volume.restrict (Metric.ball x (2 * r)),
      ‖v y‖ ≤ 1 + F y ∧ ∀ i, ‖w i y‖ ≤ L * (1 + F y) ∧ ‖G i y‖ ≤ L * (1 + F y)) →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ (h : ℕ → E4 → ℝ) (u : ℕ → E4 → Quaternion ℝ),
      (∀ n, ContDiff ℝ ∞ (h n) ∧ HasCompactSupport (h n) ∧ ContDiff ℝ ∞ (u n) ∧
        (∫ z, ‖h n z‖) ≤ A ∧ ∀ z ∈ Metric.closedBall x r, 0 ≤ h n z ∧
          ‖u n z‖ ≤ 1 + h n z ∧ ∀ i, ‖D (h n) i z‖ ≤ L * (1 + h n z) ∧
            ‖D (u n) i z‖ ≤ L * (1 + h n z)) ∧
      Tendsto (fun n => eLpNorm (fun z => u n z - v z) 2 μ) atTop (𝓝 0) := the_physical_kernel_gives_both_smooth_rows_on_one_interior_ball

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalKernelGivesBothSmoothRowsOnOneInteriorBall
