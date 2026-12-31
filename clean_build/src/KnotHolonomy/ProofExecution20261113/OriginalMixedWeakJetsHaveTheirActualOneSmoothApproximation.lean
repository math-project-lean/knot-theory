import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

universe u
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection strongSixOnWindow)

def ExpectedActualMixedWeakJetsHaveTheirSameCompactWindowApproximation : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (O K W : Set E4) (f : E4 → E) (g : Fin 4 → E4 → E)
    (h : Fin 4 → Fin 4 → E4 → E),
    let μO := (volume : Measure E4).restrict O
    let μW := (volume : Measure E4).restrict W
    IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O → MeasurableSet W → W ⊆ K →
    ContinuousOn f O → MemLp f 6 μO →
    (∀ i, MemLp (g i) 6 μO ∧ weakSixLocalDirection O f (g i) i) →
    (∀ j i, MemLp (h j i) 2 μO ∧ weakSixLocalDirection O (g i) (h j i) j) →
    ∃ (F : ℕ → E4 → E) (C : ℝ),
      0 ≤ C ∧ (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      TendstoUniformlyOn F f atTop K ∧ (∀ n x, x ∈ K → ‖F n x‖ ≤ C ∧ ‖f x‖ ≤ C) ∧
      strongSixOnWindow W F f ∧
      (∀ i, strongSixOnWindow W (fun n => D (F n) i) (g i)) ∧
      ∀ j i,
        (∀ n, MemLp (D (D (F n) i) j) 2 μW) ∧ MemLp (h j i) 2 μW ∧
        Tendsto (fun n => eLpNorm (fun x => D (D (F n) i) j x - h j i x) 2 μW) atTop (𝓝 0)

open scoped Convolution
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (μ)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
  (weakSixDirection IsStrongSixApproximation)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

open private dilRadius tendsto_dilRadius mollBump
  tendsto_mollify_dilate_eLpNorm weak_ball_mollifier_deriv eLpNorm_add_le_real from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private mollifyBall dilatedZeroExtension dilRadius_pos mollifyBall_congr_ae
  mollifyBall_derivative mollifyBall_scaled_tendsto mollifyBall_scaled_uniform
  directional_smooth continuous_memLp_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private smooth_direction compact_direction support_direction_subset memLp_supported_smul
  weak_supported_product continuous_supported_smul direction_zero_on_open_of_eq_const
  restrict_strong_six from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

local instance {E : Type u} [TopologicalSpace E] : SecondCountableTopologyEither E4 E :=
  secondCountableTopologyEither_of_left E4 E

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem memLp_cutoff_smul_two {ν : Measure E4} {χ : E4 → ℝ} {f : E4 → E}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hf : MemLp f 2 ν) :
    MemLp (fun x => χ x • f x) 2 ν :=
  (hχ.memLp_top_of_hasCompactSupport hχc ν).smul hf

private theorem integrable_cutoff_smul_two {ν : Measure E4} [IsFiniteMeasure ν]
    {χ : E4 → ℝ} {f : E4 → E}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hf : MemLp f 2 ν) :
    Integrable (fun x => χ x • f x) ν :=
  (memLp_cutoff_smul_two hχ hχc hf).integrable (by norm_num)

private theorem memLp_supported_smul_two {O : Set E4} {χ : E4 → ℝ} {f : E4 → E}
    (hO : IsOpen O) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hf : MemLp f 2 (volume.restrict O)) :
    MemLp (fun x => χ x • f x) 2 μ := by
  have hprod := memLp_cutoff_smul_two hχ hχc hf
  have hindicator := (memLp_indicator_iff_restrict hO.measurableSet).2 hprod
  have heq : O.indicator (fun x => χ x • f x) = fun x => χ x • f x := by
    funext x
    by_cases hx : x ∈ O
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)), zero_smul]
  rw [heq] at hindicator
  exact hindicator.mono_measure Measure.restrict_le_self

private theorem weak_supported_product_two {O : Set E4} {χ : E4 → ℝ} {f g : E4 → E}
    [CompleteSpace E] (hOB : O ⊆ Ball)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hf : MemLp f 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    {i : Fin 4} (hweak : weakSixLocalDirection O f g i) :
    weakSixDirection (fun x => χ x • f x)
      (fun x => D χ i x • f x + χ x • g x) i := by
  intro φ hφ hφc _
  let ν : Measure E4 := volume.restrict O
  let : IsFiniteMeasure ν :=
    ⟨(Measure.restrict_mono hOB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  let A : E4 → E := fun x => φ x • (D χ i x • f x)
  let B : E4 → E := fun x => φ x • (χ x • g x)
  let C : E4 → E := fun x => D φ i x • (χ x • f x)
  have hA : Integrable A ν :=
    integrable_cutoff_smul_two hφ.continuous hφc
      (memLp_cutoff_smul_two (smooth_direction hχ i).continuous (compact_direction hχc i) hf)
  have hB : Integrable B ν :=
    integrable_cutoff_smul_two hφ.continuous hφc (memLp_cutoff_smul_two hχ.continuous hχc hg)
  have hC : Integrable C ν :=
    integrable_cutoff_smul_two (smooth_direction hφ i).continuous (compact_direction hφc i)
      (memLp_cutoff_smul_two hχ.continuous hχc hf)
  let ψ : E4 → ℝ := fun x => χ x * φ x
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψO : tsupport ψ ⊆ O := tsupport_mul_subset_left.trans hχO
  have hweak' := hweak ψ (hχ.mul hφ) hψc hψO
  change (∫ x, ψ x • g x ∂ν) = -(∫ x, D ψ i x • f x ∂ν) at hweak'
  have hleft : (fun x => ψ x • g x) = B := by
    funext x
    dsimp [ψ, B]
    rw [mul_comm, mul_smul]
  have hright : (fun x => D ψ i x • f x) = fun x => C x + A x := by
    funext x
    change fderiv ℝ (fun y => χ y * φ y) x (S4StereographicMetric.basis i) • f x = _
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      add_smul]
    dsimp [A, C, D]
    rw [smul_smul, smul_smul, mul_comm (χ x)]
  rw [hleft, hright, integral_add hC hA] at hweak'
  have hzero (x : E4) (hx : x ∉ O) : χ x = 0 ∧ D χ i x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hχO (support_direction_subset χ i h)))⟩
  have hleftRestrict : (∫ x, A x + B x ∂μ) = ∫ x, A x + B x ∂ν :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hOB
      (fun x hx => by simp [A, B, (hzero x hx.2).1, (hzero x hx.2).2])
  have hrightRestrict : (∫ x, C x ∂μ) = ∫ x, C x ∂ν :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hOB
      (fun x hx => by simp [C, (hzero x hx.2).1])
  simpa only [smul_add] using (show (∫ x, A x + B x ∂μ) = -(∫ x, C x ∂μ) by
    rw [hleftRestrict, hrightRestrict, integral_add hA hB, hweak']
    abel)

private theorem weak_add_rows_two [CompleteSpace E] {a b c d : E4 → E}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) (hd : MemLp d 2 μ)
    {i : Fin 4} (hab : weakSixDirection a b i) (hcd : weakSixDirection c d i) :
    weakSixDirection (fun x => a x + c x) (fun x => b x + d x) i := by
  intro φ hφ hφc hφB
  simp only [smul_add]
  rw [integral_add (integrable_cutoff_smul_two hφ.continuous hφc hb)
      (integrable_cutoff_smul_two hφ.continuous hφc hd),
    integral_add
      (integrable_cutoff_smul_two (smooth_direction hφ i).continuous (compact_direction hφc i) ha)
      (integrable_cutoff_smul_two (smooth_direction hφ i).continuous (compact_direction hφc i) hc),
    hab φ hφ hφc hφB, hcd φ hφ hφc hφB, neg_add]

omit [NormedSpace ℝ E] in
private lemma dilatedZeroExtension_aestronglyMeasurable_two {v : E4 → E}
    (hv : MemLp v 2 μ) (n : ℕ) :
    AEStronglyMeasurable (dilatedZeroExtension v n) volume :=
  let hv₀ := (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  hv₀.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume (dilRadius_pos n).ne')

variable [CompleteSpace E]

private lemma mollifyBall_derivative_two (v : E4 → E) (w : Fin 4 → E4 → E)
    (hv : MemLp v 2 μ) (hw : ∀ i, MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyBall v n) ∧ HasCompactSupport (mollifyBall v n) ∧
      ∀ x ∈ Ball, ∀ i, D (mollifyBall v n) i x = dilRadius n • mollifyBall (w i) n x := by
  let P (p : ℝ≥0∞) : Prop :=
    ∀ (a : Lp E p μ) (b : Fin 4 → Lp E p μ),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball →
        ∀ i, (∫ x : E4, ψ x • b i x ∂μ) = -(∫ x : E4, D ψ i x • a x ∂μ)) →
      ContDiff ℝ ∞ (mollifyBall a n) ∧ HasCompactSupport (mollifyBall a n) ∧
        ∀ x ∈ Ball, ∀ i, D (mollifyBall a n) i x =
          ((fun y => dilRadius n • Ball.indicator (b i) (dilRadius n • y))
            ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)) x
  have hparent : P (ENNReal.ofReal 2) :=
    fun a b hb => weak_ball_mollifier_deriv (by norm_num : 1 ≤ (2 : ℝ)) a b hb n
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hparent
  let a := hv.toLp v
  let b (i : Fin 4) := (hw i).1.toLp (w i)
  have ha : (a : E4 → E) =ᵐ[μ] v := hv.coeFn_toLp
  have hb (i : Fin 4) : (b i : E4 → E) =ᵐ[μ] w i := (hw i).1.coeFn_toLp
  have hrows := hparent a b fun ψ hψ i => by
    have hleft : (∫ x : E4, ψ x • b i x ∂μ) = ∫ x : E4, ψ x • w i x ∂μ :=
      integral_congr_ae ((hb i).mono fun x hx => congrArg (ψ x • ·) hx)
    have hright : (∫ x : E4, D ψ i x • a x ∂μ) = ∫ x : E4, D ψ i x • v x ∂μ :=
      integral_congr_ae (ha.mono fun x hx => congrArg (D ψ i x • ·) hx)
    rw [hleft, hright]
    exact (hw i).2 ψ hψ.1 hψ.2.1 hψ.2.2
  rw [← mollifyBall_congr_ae ha n]
  refine ⟨hrows.1, hrows.2.1, fun x hx i => ?_⟩
  rw [hrows.2.2 x hx i, ← mollifyBall_congr_ae (hb i) n]
  let ρ := (mollBump n).normed (volume : Measure E4)
  change (∫ y, ρ (x - y) • (dilRadius n • Ball.indicator (b i) (dilRadius n • y)) ∂volume) =
    dilRadius n • ∫ y, ρ (x - y) • Ball.indicator (b i) (dilRadius n • y) ∂volume
  simp_rw [smul_comm (ρ _) (dilRadius n)]
  exact integral_smul (dilRadius n) _

private lemma mollifyBall_scaled_tendsto_two (v : E4 → E) (hv : MemLp v 2 μ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => a n • mollifyBall v n x - v x) 2 μ)
      atTop (𝓝 0) := by
  let v₀ : E4 → E := Ball.indicator v
  have hv₀ : MemLp v₀ 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  have hp2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hv₀' : MemLp v₀ (ENNReal.ofReal (2 : ℝ)) volume := by
    rw [hp2]
    exact hv₀
  have hGlobal :
      Tendsto (fun n => eLpNorm (fun x => mollifyBall v n x - v₀ x) 2 volume)
        atTop (𝓝 0) := by
    have h := tendsto_mollify_dilate_eLpNorm (by norm_num : 1 < (2 : ℝ)) hv₀'
    rw [hp2] at h
    exact h
  have hScale : Tendsto (fun n => ‖a n‖ₑ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp ha
  have hShift : Tendsto (fun n => ‖a n - 1‖ₑ) atTop (𝓝 0) := by
    have h := ha.sub_const 1
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp h
  have hMajor : Tendsto
      (fun n => ‖a n‖ₑ * eLpNorm (fun x => mollifyBall v n x - v₀ x) 2 volume +
        ‖a n - 1‖ₑ * eLpNorm v₀ 2 volume) atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul hScale
      (Or.inl one_ne_zero) hGlobal (Or.inr ENNReal.one_ne_top)
    have h₂ := ENNReal.Tendsto.mul_const hShift (Or.inr hv₀.eLpNorm_lt_top.ne)
    simpa using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMajor
    (fun _ => bot_le) fun n => ?_
  have hMoll : AEStronglyMeasurable (mollifyBall v n) volume :=
    (dilatedZeroExtension_aestronglyMeasurable_two hv n).convolution _
      (mollBump n).continuous_normed.aestronglyMeasurable
  have hAE : (fun x => a n • mollifyBall v n x - v x) =ᵐ[μ]
      (fun x => a n • (mollifyBall v n x - v₀ x) + (a n - 1) • v₀ x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hvx : v₀ x = v x := Set.indicator_of_mem hx _
    rw [hvx]
    first | module
  rw [eLpNorm_congr_ae hAE]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  refine (eLpNorm_add_le_real (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    ((hMoll.sub hv₀.aestronglyMeasurable).const_smul (a n))
    (hv₀.aestronglyMeasurable.const_smul (a n - 1))).trans_eq ?_
  exact congrArg₂ (· + ·) (eLpNorm_const_smul (a n) _ _ _)
    (eLpNorm_const_smul (a n - 1) _ _ _)

theorem the_actual_mixed_weak_jets_have_their_same_compact_window_approximation :
    ExpectedActualMixedWeakJetsHaveTheirSameCompactWindowApproximation.{u} := by
  intro E _ _ _ O K W f g h
  dsimp only
  intro hO hOB hK hKO hW hWK hfC hf hg hh
  obtain ⟨χ, U, hU, hKU, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let a : E4 → E := fun x => χ x • f x
  let b : Fin 4 → E4 → E := fun i x => D χ i x • f x + χ x • g i x
  let q : Fin 4 → Fin 4 → E4 → E := fun j i x =>
    D (D χ i) j x • f x + D χ i x • g j x + D χ j x • g i x + χ x • h j i x
  have hχ₁ i := smooth_direction hχ i
  have hχc₁ i := compact_direction hχc i
  have hχO₁ i := (support_direction_subset χ i).trans hχO
  have hχO₂ j i := (support_direction_subset (D χ i) j).trans (hχO₁ i)
  have haMem : MemLp a 6 μ := memLp_supported_smul hO hχ.continuous hχc hχO hf
  have hbf i := memLp_supported_smul hO (hχ₁ i).continuous (hχc₁ i) (hχO₁ i) hf
  have hbg i := memLp_supported_smul hO hχ.continuous hχc hχO (hg i).1
  have hbRows (i : Fin 4) : MemLp (b i) 6 μ ∧ weakSixDirection a (b i) i :=
    ⟨(hbf i).add (hbg i), weak_supported_product hOB hχ hχc hχO hf (hg i).1 (hg i).2⟩
  let : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    ⟨(Measure.restrict_mono hOB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hg₂ (i : Fin 4) : MemLp (g i) 2 (volume.restrict O) :=
    (hg i).1.mono_exponent (by norm_num)
  have hqf (j i : Fin 4) : MemLp (fun x => D (D χ i) j x • f x) 2 μ :=
    (memLp_supported_smul hO (smooth_direction (hχ₁ i) j).continuous
      (compact_direction (hχc₁ i) j) (hχO₂ j i) hf).mono_exponent (by norm_num)
  have hqg (j i : Fin 4) : MemLp (fun x => D χ i x • g j x) 2 μ :=
    (memLp_supported_smul hO (hχ₁ i).continuous (hχc₁ i) (hχO₁ i) (hg j).1).mono_exponent
      (by norm_num)
  have hqh (j i : Fin 4) : MemLp (fun x => χ x • h j i x) 2 μ :=
    memLp_supported_smul_two hO hχ.continuous hχc hχO (hh j i).1
  have hqRows (j i : Fin 4) : MemLp (q j i) 2 μ ∧ weakSixDirection (b i) (q j i) j := by
    refine ⟨(((hqf j i).add (hqg j i)).add (hqg i j)).add (hqh j i), ?_⟩
    simpa only [b, q, Pi.add_apply, add_assoc] using
      weak_add_rows_two ((hbf i).mono_exponent (by norm_num)) ((hqf j i).add (hqg j i))
        ((hbg i).mono_exponent (by norm_num)) ((hqg i j).add (hqh j i))
        (weak_supported_product hOB (hχ₁ i) (hχc₁ i) (hχO₁ i) hf (hg j).1 (hg j).2)
        (weak_supported_product_two hOB hχ hχc hχO (hg₂ i) (hh j i).1 (hh j i).2)
  let F : ℕ → E4 → E := mollifyBall a
  have hMoll (n : ℕ) := mollifyBall_derivative a b haMem hbRows n
  have hMoll₂ (n : ℕ) (i : Fin 4) :=
    mollifyBall_derivative_two (b i) (fun j => q j i)
      ((hbRows i).1.mono_exponent (by norm_num)) (fun j => hqRows j i) n
  have hDF (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ Ball) :
      D (F n) i x = dilRadius n • mollifyBall (b i) n x :=
    (hMoll n).2.2 x hx i
  have hD₂F (n : ℕ) (j i : Fin 4) (x : E4) (hx : x ∈ Ball) :
      D (D (F n) i) j x = dilRadius n ^ 2 • mollifyBall (q j i) n x := by
    have hloc : D (F n) i =ᶠ[𝓝 x] dilRadius n • mollifyBall (b i) n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hDF n i y hy
    change fderiv ℝ (D (F n) i) x (S4StereographicMetric.basis j) = _
    rw [hloc.fderiv_eq, fderiv_const_smul_field]
    change dilRadius n • D (mollifyBall (b i) n) j x = _
    rw [(hMoll₂ n i).2.2 x hx j, smul_smul, pow_two]
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (F n) := (hMoll n).1
  have hSmooth₁ (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (D (F n) i) :=
    directional_smooth (hSmooth n) i
  have hStrong : IsStrongSixApproximation F a := by
    refine ⟨fun n => continuous_memLp_restrict _ (hSmooth n).continuous, haMem, ?_⟩
    simpa only [F, one_smul] using
      mollifyBall_scaled_tendsto a haMem (fun _ => 1) tendsto_const_nhds
  have hStrong₁ (i : Fin 4) : IsStrongSixApproximation (fun n => D (F n) i) (b i) := by
    refine ⟨fun n => continuous_memLp_restrict _ (hSmooth₁ n i).continuous, (hbRows i).1, ?_⟩
    refine (mollifyBall_scaled_tendsto (b i) (hbRows i).1 dilRadius tendsto_dilRadius).congr
      (fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hDF n i x hx]
  have haC : ContinuousOn a Ball :=
    (continuous_supported_smul hO hχ.continuous hχO hfC).continuousOn
  have hKB : K ⊆ Ball := hKO.trans hOB
  have hUniform :
      TendstoUniformlyOn F a atTop K ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ K → ‖F n x‖ ≤ C ∧ ‖a x‖ ≤ C := by
    simpa only [F, one_smul] using
      mollifyBall_scaled_uniform a haMem haC (fun _ => 1) tendsto_const_nhds
        (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB
  obtain ⟨hUniform, C, hC, hBound⟩ := hUniform
  have hD i := direction_zero_on_open_of_eq_const hU hOne i
  have hD₂ j i := direction_zero_on_open_of_eq_const hU (hD i) j
  have ha : EqOn a f K := fun x hx => by simp [a, hOne x (hKU hx)]
  have hb (i : Fin 4) : EqOn (b i) (g i) K := fun x hx => by
    simp [b, hOne x (hKU hx), hD i x (hKU hx)]
  have hq (j i : Fin 4) : EqOn (q j i) (h j i) K := fun x hx => by
    simp [q, hOne x (hKU hx), hD i x (hKU hx), hD j x (hKU hx), hD₂ j i x (hKU hx)]
  have hWB : W ⊆ Ball := hWK.trans hKB
  refine ⟨F, C, hC, fun n => ⟨hSmooth n, (hMoll n).2.1⟩, hUniform.congr_right ha,
    (fun n x hx => ?_), restrict_strong_six hStrong hW hWB (ha.mono hWK),
    (fun i => restrict_strong_six (hStrong₁ i) hW hWB ((hb i).mono hWK)), ?_⟩
  · simpa only [ha hx] using hBound n x hx
  · intro j i
    let μW : Measure E4 := volume.restrict W
    have hle : μW ≤ μ := Measure.restrict_mono hWB le_rfl
    have hqAE : q j i =ᵐ[μW] h j i := ae_restrict_of_forall_mem hW ((hq j i).mono hWK)
    refine ⟨fun n => ((continuous_memLp_restrict _
      (directional_smooth (hSmooth₁ n i) j).continuous).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 6)).mono_measure hle,
      ((hqRows j i).1.mono_measure hle).ae_eq hqAE, ?_⟩
    have hDilSq : Tendsto (fun n => dilRadius n ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using tendsto_dilRadius.pow 2
    have hLimit := mollifyBall_scaled_tendsto_two (q j i) (hqRows j i).1
      (fun n => dilRadius n ^ 2) hDilSq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
      (fun _ => zero_le) (fun n => ?_)
    calc
      eLpNorm (fun x => D (D (F n) i) j x - h j i x) 2 μW =
          eLpNorm (fun x => dilRadius n ^ 2 • mollifyBall (q j i) n x - q j i x) 2 μW := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem hW, hqAE] with x hx hxeq
        rw [hD₂F n j i x (hWB hx), hxeq]
      _ ≤ _ := eLpNorm_mono_measure _ hle

end KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

