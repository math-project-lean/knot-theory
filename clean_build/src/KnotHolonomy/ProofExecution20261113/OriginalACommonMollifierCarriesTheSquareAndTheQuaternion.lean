import KnotHolonomy.ProofExecution20261113.OriginalTheActualBallMollifierTakesIntegrableWeakRowsWithOneMassBound

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal Convolution
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalTheActualBallMollifierTakesIntegrableWeakRowsWithOneMassBound
  (the_actual_ball_mollifier_takes_integrable_weak_rows_with_one_mass_bound)

namespace KnotHolonomy.ProofExecution20261113.OriginalACommonMollifierCarriesTheSquareAndTheQuaternion

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private lemma integrable_dilated_sample {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E4 → E}
    (hf : MemLp f 2 μ) {r : ℝ} (hr : 1 / 2 ≤ r)
    {ρ : E4 → ℝ} (hρ : Continuous ρ) (hs : HasCompactSupport ρ) (x : E4) :
    Integrable (fun y => ρ (x - y) • Ball.indicator f (r • y)) volume := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have h₀ : Integrable f μ := hf.integrable (by norm_num)
  have h₁ : Integrable (Ball.indicator f) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr h₀
  have h₂ : Integrable (fun y => Ball.indicator f (r • y)) volume :=
    h₁.comp_smul hrpos.ne'
  have hconv : ConvolutionExistsAt (fun y => Ball.indicator f (r • y)) ρ x
      (ContinuousLinearMap.lsmul ℝ ℝ).flip volume :=
    hs.convolutionExists_right _ h₂.locallyIntegrable hρ x
  exact hconv

theorem a_common_mollifier_carries_the_square_and_the_quaternion :
∀ (ε : ℝ), 0 < ε →
  ∃ (d : ℕ → ℝ) (η : ℕ → E4 → ℝ) (A : ℝ),
    0 ≤ A ∧ (∀ n, 1 / 2 ≤ d n ∧ d n ≤ 1) ∧ Tendsto d atTop (𝓝 1) ∧
    (∀ n, 1 - d n < ε) ∧
    (∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      (∀ y, 0 ≤ η n y) ∧ (∫ y, η n y) = 1 ∧
      Function.support (η n) ⊆ Metric.ball 0 (1 - d n)) ∧
    (let M := fun (f : E4 → ℝ) (n : ℕ) (x : E4) =>
        ∫ y, η n (x - y) • Ball.indicator f (d n • y)
     ∀ (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ), Integrable f μ →
      (∀ i, Integrable (g i) μ ∧ weakSixDirection f (g i) i) →
      ∀ n, ContDiff ℝ ∞ (M f n) ∧ HasCompactSupport (M f n) ∧
        (∀ x ∈ Ball, ∀ i, D (M f n) i x = d n • M (g i) n x) ∧
        (∫ x, ‖M f n x‖) ≤ A * ∫ x, ‖f x‖ ∂μ) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      let T := fun (f : E4 → E) (n : ℕ) (x : E4) =>
        ∫ y, η n (x - y) • Ball.indicator f (d n • y)
      ∀ (f : E4 → E) (g : Fin 4 → E4 → E), MemLp f 2 μ →
        (∀ i, MemLp (g i) 2 μ ∧ weakSixDirection f (g i) i) →
        (∀ n, ContDiff ℝ ∞ (T f n) ∧ HasCompactSupport (T f n) ∧
          ∀ x ∈ Ball, ∀ i, D (T f n) i x = d n • T (g i) n x) ∧
        Tendsto (fun n => eLpNorm (fun z => T f n z - f z) 2 μ) atTop (𝓝 0) ∧
        ∀ (n : ℕ) (x : E4), Integrable
          (fun y => η n (x - y) • Ball.indicator f (d n • y)) volume := by
  intro ε hε
  obtain ⟨d, η, A, hA, hd, hlim, hεd, hη, hscalar, htwo⟩ :=
    the_actual_ball_mollifier_takes_integrable_weak_rows_with_one_mass_bound ε hε
  refine ⟨d, η, A, hA, hd, hlim, hεd, hη, hscalar, ?_⟩
  intro E _ _ _ T f g hf hg
  obtain ⟨hrows, hconv⟩ := htwo E f g hf hg
  refine ⟨hrows, hconv, fun n x => ?_⟩
  exact integrable_dilated_sample hf (hd n).1 (hη n).1.continuous (hη n).2.1 x

private theorem checkedExpected :
  ∀ (ε : ℝ), 0 < ε →
  ∃ (d : ℕ → ℝ) (η : ℕ → E4 → ℝ) (A : ℝ),
    0 ≤ A ∧ (∀ n, 1 / 2 ≤ d n ∧ d n ≤ 1) ∧ Tendsto d atTop (𝓝 1) ∧
    (∀ n, 1 - d n < ε) ∧
    (∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      (∀ y, 0 ≤ η n y) ∧ (∫ y, η n y) = 1 ∧
      Function.support (η n) ⊆ Metric.ball 0 (1 - d n)) ∧
    (let M := fun (f : E4 → ℝ) (n : ℕ) (x : E4) =>
        ∫ y, η n (x - y) • Ball.indicator f (d n • y)
     ∀ (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ), Integrable f μ →
      (∀ i, Integrable (g i) μ ∧ weakSixDirection f (g i) i) →
      ∀ n, ContDiff ℝ ∞ (M f n) ∧ HasCompactSupport (M f n) ∧
        (∀ x ∈ Ball, ∀ i, D (M f n) i x = d n • M (g i) n x) ∧
        (∫ x, ‖M f n x‖) ≤ A * ∫ x, ‖f x‖ ∂μ) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      let T := fun (f : E4 → E) (n : ℕ) (x : E4) =>
        ∫ y, η n (x - y) • Ball.indicator f (d n • y)
      ∀ (f : E4 → E) (g : Fin 4 → E4 → E), MemLp f 2 μ →
        (∀ i, MemLp (g i) 2 μ ∧ weakSixDirection f (g i) i) →
        (∀ n, ContDiff ℝ ∞ (T f n) ∧ HasCompactSupport (T f n) ∧
          ∀ x ∈ Ball, ∀ i, D (T f n) i x = d n • T (g i) n x) ∧
        Tendsto (fun n => eLpNorm (fun z => T f n z - f z) 2 μ) atTop (𝓝 0) ∧
        ∀ (n : ℕ) (x : E4), Integrable
          (fun y => η n (x - y) • Ball.indicator f (d n • y)) volume := a_common_mollifier_carries_the_square_and_the_quaternion

end KnotHolonomy.ProofExecution20261113.OriginalACommonMollifierCarriesTheSquareAndTheQuaternion
