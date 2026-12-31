import KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal Convolution
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCoefficientSequenceApproximatesBothFourthPowerDerivatives

open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

open private dilRadius tendsto_dilRadius mollBump
  tendsto_mollify_dilate_eLpNorm eLpNorm_add_le_real from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private mollifyBall mollifyBall_scaled_uniform from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private smooth_direction compact_direction support_direction_subset memLp_supported_smul
  continuous_supported_smul direction_zero_on_open_of_eq_const from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
open private weak_supported_product_two weak_add_rows_two
  dilatedZeroExtension_aestronglyMeasurable_two mollifyBall_derivative_two from
  KnotHolonomy.ProofExecution20261113.OriginalMixedWeakJetsHaveTheirActualOneSmoothApproximation

local instance {E : Type} [TopologicalSpace E] : SecondCountableTopologyEither E4 E :=
  secondCountableTopologyEither_of_left E4 E

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Multiplication by a cutoff kills the unknown representative outside O.
private lemma supported_four {O : Set E4} {χ : E4 → ℝ} {g : E4 → E}
    (hO : IsOpen O) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hg : MemLp g 4 (volume.restrict O)) :
    MemLp (fun x => χ x • g x) 4 μ := by
  have hprod : MemLp (fun x => χ x • g x) 4 (volume.restrict O) :=
    (hχ.memLp_top_of_hasCompactSupport hχc _).smul hg
  have hind := (memLp_indicator_iff_restrict hO.measurableSet).2 hprod
  have heq : O.indicator (fun x => χ x • g x) = fun x => χ x • g x := by
    funext x
    by_cases hx : x ∈ O
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)), zero_smul]
  rw [heq] at hind
  exact hind.mono_measure Measure.restrict_le_self

variable [CompleteSpace E]

-- The weak product rule only needs exponent two. Keep both summands
-- in exponent four so that the same argument can be applied one level up.
private lemma cut_direction {O : Set E4} {χ : E4 → ℝ} {f g : E4 → E}
    {i : Fin 4} (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hf : MemLp f 4 (volume.restrict O)) (hg : MemLp g 4 (volume.restrict O))
    (hw : weakSixLocalDirection O f g i) :
    MemLp (fun x => χ x • f x) 4 μ ∧
    MemLp (fun x => D χ i x • f x + χ x • g x) 4 μ ∧
    weakSixDirection (fun x => χ x • f x) (fun x => D χ i x • f x + χ x • g x) i := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    ⟨(Measure.restrict_mono hOB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hdf := supported_four hO (smooth_direction hχ i).continuous
    (compact_direction hχc i) ((support_direction_subset χ i).trans hχO) hf
  have hg' := supported_four hO hχ.continuous hχc hχO hg
  have hf₂ : MemLp f 2 (volume.restrict O) :=
    hf.mono_exponent (by norm_num)
  have hg₂ : MemLp g 2 (volume.restrict O) :=
    hg.mono_exponent (by norm_num)
  exact ⟨supported_four hO hχ.continuous hχc hχO hf, hdf.add hg',
    weak_supported_product_two hOB hχ hχc hχO hf₂ hg₂ hw⟩

-- Apply the product rule separately to (Dᵢχ) f and χ gᵢ, in direction j.
private lemma cut_second_direction {O : Set E4} {χ : E4 → ℝ} {f : E4 → E}
    {g : Fin 4 → E4 → E} {h : Fin 4 → Fin 4 → E4 → E}
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hf : MemLp f 4 (volume.restrict O))
    (hg : ∀ i, MemLp (g i) 4 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i)
    (hh : ∀ i j, MemLp (h i j) 4 (volume.restrict O) ∧
      weakSixLocalDirection O (g i) (h i j) j) (i j : Fin 4) :
    let q := fun x => (D (D χ i) j x • f x + D χ i x • g j x) +
      (D χ j x • g i x + χ x • h i j x)
    MemLp q 4 μ ∧ weakSixDirection (fun x => D χ i x • f x + χ x • g i x) q j := by
  have hleft := cut_direction hO hOB (smooth_direction hχ i) (compact_direction hχc i)
    ((support_direction_subset χ i).trans hχO) hf (hg j).1 (hg j).2
  have hright := cut_direction hO hOB hχ hχc hχO (hg i).1 (hh i j).1 (hh i j).2
  have hleft₀ : MemLp (fun x => D χ i x • f x) 2 μ :=
    hleft.1.mono_exponent (by norm_num)
  have hleft₁ : MemLp (fun x => D (D χ i) j x • f x + D χ i x • g j x) 2 μ :=
    hleft.2.1.mono_exponent (by norm_num)
  have hright₀ : MemLp (fun x => χ x • g i x) 2 μ :=
    hright.1.mono_exponent (by norm_num)
  have hright₁ : MemLp (fun x => D χ j x • g i x + χ x • h i j x) 2 μ :=
    hright.2.1.mono_exponent (by norm_num)
  exact ⟨hleft.2.1.add hright.2.1,
    weak_add_rows_two hleft₀ hleft₁ hright₀ hright₁ hleft.2.2 hright.2.2⟩

-- The collar on which χ is identically one fixes the representatives
-- of both cut derivative rows on K, even at boundary points of K.
private lemma extend_rows {O K : Set E4} {f : E4 → E}
    {g : Fin 4 → E4 → E} {h : Fin 4 → Fin 4 → E4 → E}
    (hO : IsOpen O) (hOB : O ⊆ Ball) (hK : IsCompact K) (hKO : K ⊆ O)
    (hfc : ContinuousOn f O) (hf : MemLp f 6 (volume.restrict O))
    (hg : ∀ i, MemLp (g i) 4 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i)
    (hh : ∀ i j, MemLp (h i j) 4 (volume.restrict O) ∧
      weakSixLocalDirection O (g i) (h i j) j) :
    ∃ (a : E4 → E) (b : Fin 4 → E4 → E) (q : Fin 4 → Fin 4 → E4 → E),
      ContinuousOn a Ball ∧ MemLp a 6 μ ∧ EqOn a f K ∧
      (∀ i, MemLp (b i) 4 μ ∧ weakSixDirection a (b i) i ∧ EqOn (b i) (g i) K) ∧
      ∀ i j, MemLp (q i j) 4 μ ∧ weakSixDirection (b i) (q i j) j ∧
        EqOn (q i j) (h i j) K := by
  obtain ⟨χ, V, hV, hKV, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    ⟨(Measure.restrict_mono hOB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hf₄ : MemLp f 4 (volume.restrict O) := hf.mono_exponent (by norm_num)
  let a : E4 → E := fun x => χ x • f x
  let b : Fin 4 → E4 → E := fun i x => D χ i x • f x + χ x • g i x
  let q : Fin 4 → Fin 4 → E4 → E := fun i j x =>
    (D (D χ i) j x • f x + D χ i x • g j x) + (D χ j x • g i x + χ x • h i j x)
  have haC : ContinuousOn a Ball :=
    (continuous_supported_smul hO hχ.continuous hχO hfc).continuousOn
  have ha : MemLp a 6 μ := memLp_supported_smul hO hχ.continuous hχc hχO hf
  have haK : EqOn a f K := fun x hx => by simp [a, hOne x (hKV hx)]
  have hd i := direction_zero_on_open_of_eq_const hV hOne i
  have hd₂ i j := direction_zero_on_open_of_eq_const hV (hd i) j
  refine ⟨a, b, q, haC, ha, haK, ?_, ?_⟩
  · intro i
    have hrow := cut_direction hO hOB hχ hχc hχO hf₄ (hg i).1 (hg i).2
    refine ⟨hrow.2.1, hrow.2.2, ?_⟩
    intro x hx
    simp [b, hOne x (hKV hx), hd i x (hKV hx)]
  · intro i j
    have hrow := cut_second_direction hO hOB hχ hχc hχO hf₄ hg hh i j
    refine ⟨hrow.1, hrow.2, ?_⟩
    intro x hx
    simp [q, hOne x (hKV hx), hd i x (hKV hx), hd j x (hKV hx), hd₂ i j x (hKV hx)]

-- First compare the genuine zero extension to the unscaled global convolution.
private lemma global_four (v : E4 → E) (hv : MemLp v 4 μ) :
    Tendsto (fun n => eLpNorm (fun x => mollifyBall v n x - Ball.indicator v x)
      4 volume) atTop (𝓝 0) := by
  have hfour : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  have hv₀ : MemLp (Ball.indicator v) (ENNReal.ofReal (4 : ℝ)) volume := by
    rw [hfour]
    exact (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  have h := tendsto_mollify_dilate_eLpNorm (by norm_num : 1 < (4 : ℝ)) hv₀
  rw [hfour] at h
  exact h

-- The restriction in the left norm matters, as v is uncontrolled off Ball.
omit [CompleteSpace E] in
private lemma scaled_error_bound (v : E4 → E) (hv : MemLp v 4 μ) (n : ℕ) (c : ℝ) :
    eLpNorm (fun x => c • mollifyBall v n x - v x) 4 μ ≤
      ‖c‖ₑ * eLpNorm (fun x => mollifyBall v n x - Ball.indicator v x) 4 volume +
        ‖c - 1‖ₑ * eLpNorm (Ball.indicator v) 4 volume := by
  let v₀ : E4 → E := Ball.indicator v
  have hv₀ : MemLp v₀ 4 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  have hv₂ : MemLp v 2 μ := hv.mono_exponent (by norm_num)
  have hMoll : AEStronglyMeasurable (mollifyBall v n) volume :=
    (dilatedZeroExtension_aestronglyMeasurable_two hv₂ n).convolution _
      (mollBump n).continuous_normed.aestronglyMeasurable
  have hAE : (fun x => c • mollifyBall v n x - v x) =ᵐ[μ]
      (fun x => c • (mollifyBall v n x - v₀ x) + (c - 1) • v₀ x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hvx : v₀ x = v x := Set.indicator_of_mem hx _
    rw [hvx]
    first | module
  rw [eLpNorm_congr_ae hAE]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  refine (eLpNorm_add_le_real (by norm_num : 1 ≤ (4 : ℝ≥0∞))
    ((hMoll.sub hv₀.aestronglyMeasurable).const_smul c)
    (hv₀.aestronglyMeasurable.const_smul (c - 1))).trans_eq ?_
  exact congrArg₂ (· + ·) (eLpNorm_const_smul c _ _ _)
    (eLpNorm_const_smul (c - 1) _ _ _)

-- The dilations of the first and second rows will have different
-- scalar prefactors. Both error terms tend to zero in L⁴.
private lemma mollifyBall_scaled_tendsto_four (v : E4 → E) (hv : MemLp v 4 μ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => a n • mollifyBall v n x - v x) 4 μ)
      atTop (𝓝 0) := by
  let v₀ : E4 → E := Ball.indicator v
  have hv₀ : MemLp v₀ 4 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  have hGlobal :
      Tendsto (fun n => eLpNorm (fun x => mollifyBall v n x - v₀ x) 4 volume)
        atTop (𝓝 0) := global_four v hv
  have hScale : Tendsto (fun n => ‖a n‖ₑ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp ha
  have hShift : Tendsto (fun n => ‖a n - 1‖ₑ) atTop (𝓝 0) := by
    have h := ha.sub_const 1
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp h
  have hMajor : Tendsto
      (fun n => ‖a n‖ₑ * eLpNorm (fun x => mollifyBall v n x - v₀ x) 4 volume +
        ‖a n - 1‖ₑ * eLpNorm v₀ 4 volume) atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul hScale
      (Or.inl one_ne_zero) hGlobal (Or.inr ENNReal.one_ne_top)
    have h₂ := ENNReal.Tendsto.mul_const hShift (Or.inr hv₀.eLpNorm_lt_top.ne)
    simpa using h₁.add h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMajor
    (fun _ => bot_le) (fun n => scaled_error_bound v hv n (a n))

private lemma restricted_four {K : Set E4} (hK : IsCompact K) (hKB : K ⊆ Ball)
    {v w : E4 → E} (hv : MemLp v 4 μ) (hvw : EqOn v w K)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) (F : ℕ → E4 → E)
    (hF : ∀ n x, x ∈ Ball → F n x = a n • mollifyBall v n x) :
    Tendsto (fun n => eLpNorm (fun x => F n x - w x) 4 (volume.restrict K))
      atTop (𝓝 0) := by
  have hle : (volume : Measure E4).restrict K ≤ μ := Measure.restrict_mono hKB le_rfl
  have hlim := mollifyBall_scaled_tendsto_four v hv a ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => ?_)
  calc
    eLpNorm (fun x => F n x - w x) 4 (volume.restrict K) =
        eLpNorm (fun x => a n • mollifyBall v n x - v x) 4 (volume.restrict K) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hF n x (hKB hx), hvw hx]
    _ ≤ _ := eLpNorm_mono_measure _ hle

-- Lowering the exponent for the derivative identity does not change the
-- representative convolved in any row.
private lemma mollify_rows (v : E4 → E) (w : Fin 4 → E4 → E)
    (hv : MemLp v 4 μ) (hw : ∀ i, MemLp (w i) 4 μ ∧ weakSixDirection v (w i) i)
    (n : ℕ) :
    ContDiff ℝ ∞ (mollifyBall v n) ∧ HasCompactSupport (mollifyBall v n) ∧
    ∀ x ∈ Ball, ∀ i, D (mollifyBall v n) i x = dilRadius n • mollifyBall (w i) n x := by
  have hv₂ : MemLp v 2 μ := hv.mono_exponent (by norm_num)
  have hw₂ (i : Fin 4) : MemLp (w i) 2 μ ∧ weakSixDirection v (w i) i :=
    ⟨(hw i).1.mono_exponent (by norm_num), (hw i).2⟩
  exact mollifyBall_derivative_two v w hv₂ hw₂ n

-- The second differentiation is local on the *open ball*. Differentiating
-- an equality known only on the closed window K would not justify this step.
private lemma twice_mollified {a : E4 → E} {b : Fin 4 → E4 → E}
    {q : Fin 4 → Fin 4 → E4 → E} (ha : MemLp a 6 μ)
    (hb : ∀ i, MemLp (b i) 4 μ ∧ weakSixDirection a (b i) i)
    (hq : ∀ i j, MemLp (q i j) 4 μ ∧ weakSixDirection (b i) (q i j) j) :
    let F := mollifyBall a
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
    (∀ i n x, x ∈ Ball → D (F n) i x = dilRadius n • mollifyBall (b i) n x) ∧
    ∀ i j n x, x ∈ Ball →
      D (D (F n) i) j x = dilRadius n ^ 2 • mollifyBall (q i j) n x := by
  have ha₄ : MemLp a 4 μ := ha.mono_exponent (by norm_num)
  let F := mollifyBall a
  have hm (n : ℕ) := mollify_rows a b ha₄ hb n
  have hmb (i : Fin 4) (n : ℕ) := mollify_rows (b i) (q i) (hb i).1 (hq i) n
  have hfirst (i : Fin 4) (n : ℕ) (x : E4) (hx : x ∈ Ball) :
      D (F n) i x = dilRadius n • mollifyBall (b i) n x :=
    (hm n).2.2 x hx i
  refine ⟨fun n => ⟨(hm n).1, (hm n).2.1⟩, hfirst, ?_⟩
  intro i j n x hx
  have hloc : D (F n) i =ᶠ[𝓝 x] dilRadius n • mollifyBall (b i) n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact hfirst i n y hy
  change fderiv ℝ (D (F n) i) x (S4StereographicMetric.basis j) = _
  rw [hloc.fderiv_eq, fderiv_const_smul_field]
  change dilRadius n • D (mollifyBall (b i) n) j x = _
  rw [(hmb i n).2.2 x hx j, smul_smul, pow_two]

private lemma uniform_on_window {K : Set E4} {a f : E4 → E}
    (hK : IsCompact K) (hKB : K ⊆ Ball)
    (ha : MemLp a 6 μ) (hac : ContinuousOn a Ball) (heq : EqOn a f K) :
    TendstoUniformlyOn (mollifyBall a) f atTop K := by
  have hlim := mollifyBall_scaled_uniform a ha hac (fun _ => 1) tendsto_const_nhds
    (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB
  have hlim' : TendstoUniformlyOn (mollifyBall a) a atTop K := by
    simpa only [one_smul] using hlim.1
  exact hlim'.congr_right heq

theorem the_same_smooth_coefficient_sequence_approximates_both_fourth_power_derivatives :
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (O K : Set E4), IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
  ∀ (f : E4 → E) (g : Fin 4 → E4 → E) (h : Fin 4 → Fin 4 → E4 → E),
    ContinuousOn f O → MemLp f 6 (volume.restrict O) →
    (∀ i, MemLp (g i) 4 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    (∀ i j, MemLp (h i j) 4 (volume.restrict O) ∧
      weakSixLocalDirection O (g i) (h i j) j) →
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      TendstoUniformlyOn F f atTop K ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 4
        (volume.restrict K)) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm (fun x => D (D (F n) i) j x - h i j x) 4
        (volume.restrict K)) atTop (𝓝 0) := by
  intro E _ _ _ O K hO hOB hK hKO f g h hfc hf hg hh
  obtain ⟨a, b, q, hac, ha, haK, hb, hq⟩ := extend_rows hO hOB hK hKO hfc hf hg hh
  have hKB : K ⊆ Ball := hKO.trans hOB
  have hb' (i : Fin 4) : MemLp (b i) 4 μ ∧ weakSixDirection a (b i) i :=
    ⟨(hb i).1, (hb i).2.1⟩
  have hq' (i j : Fin 4) : MemLp (q i j) 4 μ ∧ weakSixDirection (b i) (q i j) j :=
    ⟨(hq i j).1, (hq i j).2.1⟩
  obtain ⟨hs, hfirst, hsecond⟩ := twice_mollified ha hb' hq'
  let F := mollifyBall a
  refine ⟨F, hs, uniform_on_window hK hKB ha hac haK, ?_, ?_⟩
  · intro i
    exact restricted_four hK hKB (hb i).1 (hb i).2.2 dilRadius tendsto_dilRadius
      (fun n => D (F n) i) (hfirst i)
  · intro i j
    have hdil : Tendsto (fun n => dilRadius n ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using tendsto_dilRadius.pow 2
    exact restricted_four hK hKB (hq i j).1 (hq i j).2.2 (fun n => dilRadius n ^ 2) hdil
      (fun n => D (D (F n) i) j) (hsecond i j)

private theorem checkedExpected :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (O K : Set E4), IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
  ∀ (f : E4 → E) (g : Fin 4 → E4 → E) (h : Fin 4 → Fin 4 → E4 → E),
    ContinuousOn f O → MemLp f 6 (volume.restrict O) →
    (∀ i, MemLp (g i) 4 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    (∀ i j, MemLp (h i j) 4 (volume.restrict O) ∧
      weakSixLocalDirection O (g i) (h i j) j) →
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      TendstoUniformlyOn F f atTop K ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 4
        (volume.restrict K)) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm (fun x => D (D (F n) i) j x - h i j x) 4
        (volume.restrict K)) atTop (𝓝 0) := the_same_smooth_coefficient_sequence_approximates_both_fourth_power_derivatives

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCoefficientSequenceApproximatesBothFourthPowerDerivatives
