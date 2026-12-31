import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
import KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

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

open private finrank_E4 dilRadius dilRadius_bounds tendsto_dilRadius mollBump
  weak_ball_mollifier_deriv from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private dilatedZeroExtension mollifyBall dilRadius_pos mollifyBall_congr_ae from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private mollifyBall_derivative_two mollifyBall_scaled_tendsto_two from
  KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualBallMollifierTakesIntegrableWeakRowsWithOneMassBound

local instance {E : Type} [TopologicalSpace E] : SecondCountableTopologyEither E4 E :=
  secondCountableTopologyEither_of_left E4 E

private lemma dilation_interval (k : ℕ) :
    1 / 2 ≤ dilRadius k ∧ dilRadius k ≤ 1 := by
  have h := dilRadius_bounds k
  exact ⟨le_trans (by norm_num) h.1, h.2.1.le⟩

private lemma small_from_start {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n : ℕ, 1 - dilRadius (n + m) < ε := by
  have hlim : Tendsto (fun k => 1 - dilRadius k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_dilRadius
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨m, fun n => hm (n + m) (Nat.le_add_left m n)⟩

private lemma kernel_support (k : ℕ) :
    Function.support ((mollBump k).normed volume) ⊆
      Metric.ball (0 : E4) (1 - dilRadius k) := by
  rw [(mollBump k).support_normed_eq]
  apply Metric.ball_subset_ball
  change (1 - dilRadius k) / 4 ≤ 1 - dilRadius k
  linarith [(dilRadius_bounds k).2.1]

private lemma kernel_properties (k : ℕ) :
    let ρ := (mollBump k).normed (volume : Measure E4)
    ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ (∫ y, ρ y) = 1 ∧
      Function.support ρ ⊆ Metric.ball 0 (1 - dilRadius k) := by
  intro ρ
  exact ⟨(mollBump k).contDiff_normed, (mollBump k).hasCompactSupport_normed,
    (mollBump k).nonneg_normed, (mollBump k).integral_normed, kernel_support k⟩

-- The endpoint estimate uses the integral of the convolution of the norm.
-- This avoids the conjugate-exponent step in the higher-p estimate.
private lemma pointwise_convolution_bound (u ρ : E4 → ℝ)
    (hρ : ∀ y, 0 ≤ ρ y) (x : E4) :
    ‖(u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x‖ ≤
      ((fun y => ‖u y‖) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x := by
  change ‖∫ y, ρ (x - y) • u y‖ ≤ ∫ y, ρ (x - y) • ‖u y‖
  refine (norm_integral_le_integral_norm (fun y => ρ (x - y) • u y)).trans_eq ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => norm_smul_of_nonneg (hρ (x - y)) (u y)

private lemma convolution_mass_bound {u ρ : E4 → ℝ}
    (hu : Integrable u volume) (hρ : Integrable ρ volume)
    (hpos : ∀ y, 0 ≤ ρ y) (hone : (∫ y, ρ y) = 1) :
    (∫ x, ‖(u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x‖) ≤
      ∫ y, ‖u y‖ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hleft : Integrable (fun x => ‖(u ⋆[L, volume] ρ) x‖) volume :=
    (hu.integrable_convolution L hρ).norm
  have hright :
      Integrable ((fun y => ‖u y‖) ⋆[L, volume] ρ) volume :=
    hu.norm.integrable_convolution L hρ
  calc
    (∫ x, ‖(u ⋆[L, volume] ρ) x‖) ≤
        ∫ x, ((fun y => ‖u y‖) ⋆[L, volume] ρ) x :=
      integral_mono hleft hright (pointwise_convolution_bound u ρ hpos)
    _ = L (∫ y, ‖u y‖) (∫ y, ρ y) := integral_convolution L hu.norm hρ
    _ = ∫ y, ‖u y‖ := by
      rw [hone]
      exact one_smul ℝ _

private lemma dilation_cost (k : ℕ) : (dilRadius k ^ 4)⁻¹ ≤ 16 := by
  have hlo : (1 / 2 : ℝ) ^ 4 ≤ dilRadius k ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (dilation_interval k).1 4
  calc
    (dilRadius k ^ 4)⁻¹ ≤ ((1 / 2 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) hlo
    _ = 16 := by norm_num

private lemma dilated_mass (f : E4 → ℝ) (k : ℕ) :
    (∫ y, ‖dilatedZeroExtension f k y‖) =
      (dilRadius k ^ 4)⁻¹ * ∫ x, ‖f x‖ ∂μ := by
  let U := fun y => ‖Ball.indicator f y‖
  have hU : (∫ y, U y) = ∫ x, ‖f x‖ ∂μ := by
    simp only [U, norm_indicator_eq_indicator_norm]
    exact integral_indicator Metric.isOpen_ball.measurableSet
  have hd := Measure.integral_comp_smul_of_nonneg (volume : Measure E4)
    U (dilRadius k) (hR := (dilRadius_pos k).le)
  have hdim : Module.finrank ℝ E4 = 4 := finrank_E4
  rw [hdim, hU, smul_eq_mul] at hd
  exact hd

private lemma scalar_mass_bound {f : E4 → ℝ} (hf : Integrable f μ) (k : ℕ) :
    (∫ x, ‖mollifyBall f k x‖) ≤ 16 * ∫ x, ‖f x‖ ∂μ := by
  have hext : Integrable (Ball.indicator f) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hf
  have hd : Integrable (dilatedZeroExtension f k) volume :=
    hext.comp_smul (dilRadius_pos k).ne'
  have hρ : Integrable ((mollBump k).normed volume) volume :=
    (mollBump k).integrable_normed
  calc
    (∫ x, ‖mollifyBall f k x‖) ≤ ∫ y, ‖dilatedZeroExtension f k y‖ :=
      convolution_mass_bound hd hρ (mollBump k).nonneg_normed (mollBump k).integral_normed
    _ = (dilRadius k ^ 4)⁻¹ * ∫ x, ‖f x‖ ∂μ := dilated_mass f k
    _ ≤ 16 * ∫ x, ‖f x‖ ∂μ :=
      mul_le_mul_of_nonneg_right (dilation_cost k) (integral_nonneg fun x => norm_nonneg (f x))

-- Pass the L¹ rows through the actual Lp representatives used by the
-- distributional derivative theorem, then return to the supplied functions.
private lemma weak_test_on_representatives
    {f g a b : E4 → ℝ} {i : Fin 4} (hw : weakSixDirection f g i)
    (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g)
    {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball) :
    (∫ x, ψ x • b x ∂μ) = -(∫ x, D ψ i x • a x ∂μ) := by
  have hleft : (∫ x, ψ x • b x ∂μ) = ∫ x, ψ x • g x ∂μ :=
    integral_congr_ae (hb.mono fun x hx => congrArg (ψ x • ·) hx)
  have hright : (∫ x, D ψ i x • a x ∂μ) = ∫ x, D ψ i x • f x ∂μ :=
    integral_congr_ae (ha.mono fun x hx => congrArg (D ψ i x • ·) hx)
  rw [hleft, hright]
  exact hw ψ hψ.1 hψ.2.1 hψ.2.2

private lemma pull_dilation_out (b : E4 → ℝ) (k : ℕ) (x : E4) :
    ((fun y => dilRadius k • Ball.indicator b (dilRadius k • y))
        ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump k).normed volume)) x =
      dilRadius k • mollifyBall b k x := by
  let ρ := (mollBump k).normed (volume : Measure E4)
  change (∫ y, ρ (x - y) • (dilRadius k • Ball.indicator b (dilRadius k • y))) =
    dilRadius k • ∫ y, ρ (x - y) • Ball.indicator b (dilRadius k • y)
  simp_rw [smul_comm (ρ _) (dilRadius k)]
  exact integral_smul (dilRadius k) _

private lemma scalar_rows (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ)
    (hf : Integrable f μ)
    (hg : ∀ i, Integrable (g i) μ ∧ weakSixDirection f (g i) i)
    (k : ℕ) :
    ContDiff ℝ ∞ (mollifyBall f k) ∧ HasCompactSupport (mollifyBall f k) ∧
      ∀ x ∈ Ball, ∀ i, D (mollifyBall f k) i x =
        dilRadius k • mollifyBall (g i) k x := by
  let P (p : ℝ≥0∞) : Prop :=
    ∀ (a : Lp ℝ p μ) (b : Fin 4 → Lp ℝ p μ),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball →
        ∀ i, (∫ x : E4, ψ x • b i x ∂μ) = -(∫ x : E4, D ψ i x • a x ∂μ)) →
      ContDiff ℝ ∞ (mollifyBall a k) ∧ HasCompactSupport (mollifyBall a k) ∧
        ∀ x ∈ Ball, ∀ i, D (mollifyBall a k) i x =
          ((fun y => dilRadius k • Ball.indicator (b i) (dilRadius k • y))
            ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump k).normed volume)) x
  have hparent : P (ENNReal.ofReal 1) :=
    fun a b hb => weak_ball_mollifier_deriv (le_refl (1 : ℝ)) a b hb k
  rw [ENNReal.ofReal_one] at hparent
  have hf₁ : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hg₁ (i : Fin 4) : MemLp (g i) 1 μ := memLp_one_iff_integrable.mpr (hg i).1
  let a := hf₁.toLp f
  let b (i : Fin 4) := (hg₁ i).toLp (g i)
  have ha : (a : E4 → ℝ) =ᵐ[μ] f := hf₁.coeFn_toLp
  have hb (i : Fin 4) : (b i : E4 → ℝ) =ᵐ[μ] g i := (hg₁ i).coeFn_toLp
  have hrows := hparent a b fun ψ hψ i =>
    weak_test_on_representatives (hg i).2 ha (hb i) hψ
  rw [← mollifyBall_congr_ae ha k]
  refine ⟨hrows.1, hrows.2.1, fun x hx i => ?_⟩
  rw [hrows.2.2 x hx i, ← mollifyBall_congr_ae (hb i) k]
  exact pull_dilation_out (b i) k x

-- Identify the exposed integral as a function, before taking either a
-- derivative or a limit. The very same identity applies to all four rows.
private lemma shifted_mollifier (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) :
    (fun (v : E4 → E) (n : ℕ) (x : E4) =>
      ∫ y, (mollBump (n + m)).normed volume (x - y) •
        Ball.indicator v (dilRadius (n + m) • y)) =
    (fun (v : E4 → E) (n : ℕ) => mollifyBall v (n + m)) := by
  funext v n x
  change (∫ y, (mollBump (n + m)).normed volume (x - y) •
    dilatedZeroExtension v (n + m) y) =
      (dilatedZeroExtension v (n + m)
        ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          ((mollBump (n + m)).normed volume)) x
  rfl

private lemma shifted_convergence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E4 → E) (hf : MemLp f 2 μ) (m : ℕ) :
    Tendsto (fun n => eLpNorm (fun x => mollifyBall f (n + m) x - f x) 2 μ)
      atTop (𝓝 0) := by
  have hfull : Tendsto (fun k => eLpNorm (fun x => mollifyBall f k x - f x) 2 μ)
      atTop (𝓝 0) := by
    simpa only [one_smul] using
      mollifyBall_scaled_tendsto_two f hf (fun _ => 1) tendsto_const_nhds
  exact hfull.comp (tendsto_add_atTop_nat m)

theorem the_actual_ball_mollifier_takes_integrable_weak_rows_with_one_mass_bound :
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
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      let T := fun (f : E4 → E) (n : ℕ) (x : E4) =>
        ∫ y, η n (x - y) • Ball.indicator f (d n • y)
      ∀ (f : E4 → E) (g : Fin 4 → E4 → E), MemLp f 2 μ →
        (∀ i, MemLp (g i) 2 μ ∧ weakSixDirection f (g i) i) →
        (∀ n, ContDiff ℝ ∞ (T f n) ∧ HasCompactSupport (T f n) ∧
          ∀ x ∈ Ball, ∀ i, D (T f n) i x = d n • T (g i) n x) ∧
        Tendsto (fun n => eLpNorm (fun z => T f n z - f z) 2 μ) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨m, hm⟩ := small_from_start hε
  let d (n : ℕ) := dilRadius (n + m)
  let η (n : ℕ) := (mollBump (n + m)).normed (volume : Measure E4)
  have hd : Tendsto d atTop (𝓝 1) := tendsto_dilRadius.comp (tendsto_add_atTop_nat m)
  refine ⟨d, η, 16, by norm_num, fun n => dilation_interval (n + m), hd, hm,
    fun n => kernel_properties (n + m), ?_, ?_⟩
  · intro M f g hf hg n
    have hM : M = fun (v : E4 → ℝ) n => mollifyBall v (n + m) :=
      shifted_mollifier ℝ m
    rw [hM]
    obtain ⟨hcd, hc, hderiv⟩ := scalar_rows f g hf hg (n + m)
    exact ⟨hcd, hc, hderiv, scalar_mass_bound hf (n + m)⟩
  · intro E _ _ _ T f g hf hg
    have hT : T = fun (v : E4 → E) n => mollifyBall v (n + m) :=
      shifted_mollifier E m
    rw [hT]
    exact ⟨fun n => mollifyBall_derivative_two f g hf hg (n + m),
      shifted_convergence f hf m⟩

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
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      let T := fun (f : E4 → E) (n : ℕ) (x : E4) =>
        ∫ y, η n (x - y) • Ball.indicator f (d n • y)
      ∀ (f : E4 → E) (g : Fin 4 → E4 → E), MemLp f 2 μ →
        (∀ i, MemLp (g i) 2 μ ∧ weakSixDirection f (g i) i) →
        (∀ n, ContDiff ℝ ∞ (T f n) ∧ HasCompactSupport (T f n) ∧
          ∀ x ∈ Ball, ∀ i, D (T f n) i x = d n • T (g i) n x) ∧
        Tendsto (fun n => eLpNorm (fun z => T f n z - f z) 2 μ) atTop (𝓝 0) := the_actual_ball_mollifier_takes_integrable_weak_rows_with_one_mass_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheActualBallMollifierTakesIntegrableWeakRowsWithOneMassBound
