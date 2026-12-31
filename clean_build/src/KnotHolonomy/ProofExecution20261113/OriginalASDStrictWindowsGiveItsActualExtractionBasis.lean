import KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckGivesItsActualCollar
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDStrictWindowsGiveItsActualExtractionBasis

universe u v w z

def actualTemporalTail {Ω : Type u} [MeasurableSpace Ω] {F : Type v} [NormedAddCommGroup F]
    {μ : Measure Ω} (time : Ω → ℝ) (b : Lp F 2 μ) (r : ℝ) : ℝ :=
  ∫ q in {q | r ≤ time q}, ‖b q‖ ^ 2 ∂μ

def actualTemporalMiddle {Ω : Type u} [MeasurableSpace Ω] {F : Type v} [NormedAddCommGroup F]
    {μ : Measure Ω} (time : Ω → ℝ) (b : Lp F 2 μ) (r s : ℝ) : ℝ :=
  ∫ q in {q | r ≤ time q ∧ time q < s}, ‖b q‖ ^ 2 ∂μ

def originalRankedStrictWindow {X : Type w} {M : Type z}
    (q : X → M) (label : X → ℕ → Prop) (middle : X → ℝ)
    (high : ℕ → X → ℝ) (length : X → ℝ) (ε : ℝ) (R : ℝ) (n : ℕ) : Set M :=
  q '' {x | label x n ∧ middle x < ε ∧ (∀ i < n, high i x < ε) ∧ R < length x}

private theorem lp_two_norm_sq_integrable_and_integral
    {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} (b : Lp F 2 μ) :
    Integrable (fun q => ‖b q‖ ^ 2) μ ∧ ∫ q, ‖b q‖ ^ 2 ∂μ = ‖b‖ ^ 2 := by
  have hMem : MemLp b 2 μ := Lp.memLp b
  have hMeas : AEStronglyMeasurable b μ := Lp.aestronglyMeasurable b
  have hSqInt : Integrable (fun q => ‖b q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hMeas).mp hMem
  refine ⟨hSqInt, ?_⟩
  have hNonneg : 0 ≤ ∫ q, ‖b q‖ ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
  have hEnormEq :
      (fun q => ‖b q‖ₑ ^ (2 : ℝ)) = fun q => ENNReal.ofReal (‖b q‖ ^ 2) := by
    funext q
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hLint :
      (∫⁻ q, ‖b q‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ q, ‖b q‖ ^ 2 ∂μ) := by
    rw [hEnormEq,
      ← ofReal_integral_eq_lintegral_ofReal hSqInt (Eventually.of_forall fun q => sq_nonneg _)]
  have hNorm : ‖b‖ = Real.sqrt (∫ q, ‖b q‖ ^ 2 ∂μ) := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hMeas,
      ENNReal.toReal_ofNat, hLint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hNonneg,
      Real.sqrt_eq_rpow]
  rw [hNorm, Real.sq_sqrt hNonneg]

private theorem lp_two_norm_mul_integrable_and_le
    {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} (b c : Lp F 2 μ) :
    Integrable (fun q => ‖b q‖ * ‖c q‖) μ ∧
      ∫ q, ‖b q‖ * ‖c q‖ ∂μ ≤ ‖b‖ * ‖c‖ := by
  obtain ⟨hbInt, hbEq⟩ := lp_two_norm_sq_integrable_and_integral b
  obtain ⟨hcInt, hcEq⟩ := lp_two_norm_sq_integrable_and_integral c
  have hMeas : AEStronglyMeasurable (fun q => ‖b q‖ * ‖c q‖) μ :=
    (Lp.aestronglyMeasurable b).norm.mul (Lp.aestronglyMeasurable c).norm
  have hDom : Integrable (fun q => (‖b q‖ ^ 2 + ‖c q‖ ^ 2) / 2) μ :=
    (hbInt.add hcInt).div_const 2
  have hProdInt : Integrable (fun q => ‖b q‖ * ‖c q‖) μ := by
    refine hDom.mono' hMeas (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖b q‖ - ‖c q‖)]
  refine ⟨hProdInt, ?_⟩
  let I : ℝ := ∫ q, ‖b q‖ * ‖c q‖ ∂μ
  have hInonneg : 0 ≤ I :=
    integral_nonneg fun q => mul_nonneg (norm_nonneg (b q)) (norm_nonneg (c q))
  have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖b‖ ^ 2 - 2 * t * I + ‖c‖ ^ 2 := by
    intro t
    have hNonneg : 0 ≤ ∫ q, (t * ‖b q‖ - ‖c q‖) ^ 2 ∂μ :=
      integral_nonneg fun q => sq_nonneg _
    have hExpand :
        (fun q => (t * ‖b q‖ - ‖c q‖) ^ 2) =
          fun q => (t ^ 2 * ‖b q‖ ^ 2 - (2 * t) * (‖b q‖ * ‖c q‖)) + ‖c q‖ ^ 2 := by
      funext q
      ring
    have hSubInt : Integrable (fun q => t ^ 2 * ‖b q‖ ^ 2 - (2 * t) * (‖b q‖ * ‖c q‖)) μ :=
      (hbInt.const_mul (t ^ 2)).sub (hProdInt.const_mul (2 * t))
    rw [hExpand, integral_add hSubInt hcInt,
      integral_sub (hbInt.const_mul (t ^ 2)) (hProdInt.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hbEq, hcEq] at hNonneg
    change 0 ≤ t ^ 2 * ‖b‖ ^ 2 - 2 * t * I + ‖c‖ ^ 2
    linarith
  by_cases hb0 : ‖b‖ = 0
  · have hIle0 : I ≤ 0 := by
      by_contra hNot
      have hPos : 0 < I := lt_of_not_ge hNot
      have hSpec := hQuad ((‖c‖ ^ 2 + 1) / (2 * I))
      rw [hb0] at hSpec
      have hDen : 2 * I ≠ 0 := by linarith
      have hCancel : 2 * ((‖c‖ ^ 2 + 1) / (2 * I)) * I = ‖c‖ ^ 2 + 1 := by
        field_simp [hDen]
      linarith
    rw [hb0, zero_mul]
    exact hIle0
  · have hbPos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0)
    have hb2Pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hbPos
    have hSpec := hQuad (I / ‖b‖ ^ 2)
    have hMul : 0 ≤ ((I / ‖b‖ ^ 2) ^ 2 * ‖b‖ ^ 2 - 2 * (I / ‖b‖ ^ 2) * I + ‖c‖ ^ 2) * ‖b‖ ^ 2 :=
      mul_nonneg hSpec hb2Pos.le
    have hSimp :
        ((I / ‖b‖ ^ 2) ^ 2 * ‖b‖ ^ 2 - 2 * (I / ‖b‖ ^ 2) * I + ‖c‖ ^ 2) * ‖b‖ ^ 2 =
          (‖b‖ * ‖c‖) ^ 2 - I ^ 2 := by
      field_simp [hb2Pos.ne']
      ring
    have hSq : I ^ 2 ≤ (‖b‖ * ‖c‖) ^ 2 := by linarith
    have hBC : 0 ≤ ‖b‖ * ‖c‖ := mul_nonneg (norm_nonneg b) (norm_nonneg c)
    by_contra hNot
    have hLt : ‖b‖ * ‖c‖ < I := lt_of_not_ge hNot
    nlinarith

private theorem lp_two_setIntegral_norm_sq_diff_le
    {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} (S : Set Ω) (b b' : Lp F 2 μ) :
    |∫ q in S, ‖b q‖ ^ 2 ∂μ - ∫ q in S, ‖b' q‖ ^ 2 ∂μ| ≤
      (‖b‖ + ‖b'‖) * ‖b - b'‖ := by
  obtain ⟨hbInt, _⟩ := lp_two_norm_sq_integrable_and_integral b
  obtain ⟨hb'Int, _⟩ := lp_two_norm_sq_integrable_and_integral b'
  obtain ⟨hbcInt, hbcLe⟩ := lp_two_norm_mul_integrable_and_le b (b - b')
  obtain ⟨hb'cInt, hb'cLe⟩ := lp_two_norm_mul_integrable_and_le b' (b - b')
  have hSumEq :
      (fun q => (‖b q‖ + ‖b' q‖) * ‖(b - b') q‖) =
        fun q => ‖b q‖ * ‖(b - b') q‖ + ‖b' q‖ * ‖(b - b') q‖ := by
    funext q
    ring
  have hSumInt : Integrable (fun q => (‖b q‖ + ‖b' q‖) * ‖(b - b') q‖) μ := by
    rw [hSumEq]
    exact hbcInt.add hb'cInt
  have hSubInt : IntegrableOn (fun q => ‖b q‖ ^ 2 - ‖b' q‖ ^ 2) S μ :=
    hbInt.integrableOn.sub hb'Int.integrableOn
  have hAbsSubInt : IntegrableOn (fun q => |‖b q‖ ^ 2 - ‖b' q‖ ^ 2|) S μ := by
    change Integrable (fun q => |‖b q‖ ^ 2 - ‖b' q‖ ^ 2|) (μ.restrict S)
    simpa only [Real.norm_eq_abs] using hSubInt.norm
  have hAeSub : ∀ᵐ q ∂μ.restrict S, (b - b') q = b q - b' q :=
    ae_restrict_of_ae (Lp.coeFn_sub b b')
  have hAeLe :
      ∀ᵐ q ∂μ.restrict S,
        |‖b q‖ ^ 2 - ‖b' q‖ ^ 2| ≤ (‖b q‖ + ‖b' q‖) * ‖(b - b') q‖ := by
    filter_upwards [hAeSub] with q hq
    have hFact : |‖b q‖ ^ 2 - ‖b' q‖ ^ 2| = (‖b q‖ + ‖b' q‖) * |‖b q‖ - ‖b' q‖| := by
      have hDiff : ‖b q‖ ^ 2 - ‖b' q‖ ^ 2 = (‖b q‖ + ‖b' q‖) * (‖b q‖ - ‖b' q‖) := by ring
      rw [hDiff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hFact, hq]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (b q) (b' q))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    |∫ q in S, ‖b q‖ ^ 2 ∂μ - ∫ q in S, ‖b' q‖ ^ 2 ∂μ|
        = |∫ q in S, (‖b q‖ ^ 2 - ‖b' q‖ ^ 2) ∂μ| := by
          rw [integral_sub hbInt.integrableOn hb'Int.integrableOn]
    _ ≤ ∫ q in S, |‖b q‖ ^ 2 - ‖b' q‖ ^ 2| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μ.restrict S) (fun q => ‖b q‖ ^ 2 - ‖b' q‖ ^ 2)
    _ ≤ ∫ q in S, (‖b q‖ + ‖b' q‖) * ‖(b - b') q‖ ∂μ :=
          integral_mono_ae hAbsSubInt hSumInt.integrableOn hAeLe
    _ ≤ ∫ q, (‖b q‖ + ‖b' q‖) * ‖(b - b') q‖ ∂μ :=
          setIntegral_le_integral hSumInt (Eventually.of_forall fun q =>
            mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    _ = ∫ q, ‖b q‖ * ‖(b - b') q‖ ∂μ + ∫ q, ‖b' q‖ * ‖(b - b') q‖ ∂μ := by
          rw [hSumEq, integral_add hbcInt hb'cInt]
    _ ≤ ‖b‖ * ‖b - b'‖ + ‖b'‖ * ‖b - b'‖ := add_le_add hbcLe hb'cLe
    _ = (‖b‖ + ‖b'‖) * ‖b - b'‖ := by ring

theorem the_actual_temporal_tail_and_middle_preserve_energy_and_the_l2_difference :
∀ (Ω : Type u) [MeasurableSpace Ω] (F : Type v) [NormedAddCommGroup F]
    (μ : Measure Ω) (time : Ω → ℝ),
    Measurable time →
    ∀ (b b' : Lp F 2 μ) (r s : ℝ),
      0 ≤ actualTemporalTail time b r ∧
      0 ≤ actualTemporalMiddle time b r s ∧
      (r ≤ s → actualTemporalTail time b r =
        actualTemporalMiddle time b r s + actualTemporalTail time b s) ∧
      |actualTemporalTail time b r - actualTemporalTail time b' r| ≤
        (‖b‖ + ‖b'‖) * ‖b - b'‖ ∧
      |actualTemporalMiddle time b r s - actualTemporalMiddle time b' r s| ≤
        (‖b‖ + ‖b'‖) * ‖b - b'‖ := by
  intro Ω _ F _ μ time htime b b' r s
  obtain ⟨hbInt, _⟩ := lp_two_norm_sq_integrable_and_integral b
  refine ⟨integral_nonneg fun q => sq_nonneg _,
    integral_nonneg fun q => sq_nonneg _, ?_,
    lp_two_setIntegral_norm_sq_diff_le {q | r ≤ time q} b b',
    lp_two_setIntegral_norm_sq_diff_le {q | r ≤ time q ∧ time q < s} b b'⟩
  intro hrs
  let Sr : Set Ω := {q | r ≤ time q}
  let Sm : Set Ω := {q | r ≤ time q ∧ time q < s}
  let Ss : Set Ω := {q | s ≤ time q}
  have hSrMeas : MeasurableSet Sr := htime measurableSet_Ici
  have hSmMeas : MeasurableSet Sm := htime measurableSet_Ico
  have hSsMeas : MeasurableSet Ss := htime measurableSet_Ici
  have hIndEq :
      Sr.indicator (fun q => ‖b q‖ ^ 2) =
        fun q => Sm.indicator (fun q => ‖b q‖ ^ 2) q + Ss.indicator (fun q => ‖b q‖ ^ 2) q := by
    funext q
    by_cases h1 : r ≤ time q
    · by_cases h2 : time q < s
      · have hns : ¬ s ≤ time q := not_le.mpr h2
        simp [Sr, Sm, Ss, h1, h2, hns]
      · have hs : s ≤ time q := not_lt.mp h2
        simp [Sr, Sm, Ss, h1, h2, hs]
    · have hns : ¬ s ≤ time q := fun hs => h1 (hrs.trans hs)
      simp [Sr, Sm, Ss, h1, hns]
  change ∫ q in Sr, ‖b q‖ ^ 2 ∂μ =
    (∫ q in Sm, ‖b q‖ ^ 2 ∂μ) + ∫ q in Ss, ‖b q‖ ^ 2 ∂μ
  rw [← integral_indicator hSrMeas, ← integral_indicator hSmMeas, ← integral_indicator hSsMeas,
    hIndEq, integral_add (hbInt.indicator hSmMeas) (hbInt.indicator hSsMeas)]

private theorem actualTemporalMiddle_eq_tail_sub_tail_max
    {Ω : Type u} [MeasurableSpace Ω] {F : Type v} [NormedAddCommGroup F]
    {μ : Measure Ω} {time : Ω → ℝ} (htime : Measurable time)
    (b : Lp F 2 μ) (r s : ℝ) :
    actualTemporalMiddle time b r s =
      actualTemporalTail time b r - actualTemporalTail time b (max r s) := by
  by_cases hrs : r ≤ s
  · rw [max_eq_right hrs]
    have hSplit :=
      (the_actual_temporal_tail_and_middle_preserve_energy_and_the_l2_difference
        Ω F μ time htime b b r s).2.2.1 hrs
    linarith
  · rw [max_eq_left (le_of_not_ge hrs), sub_self]
    have hEmpty : {q | r ≤ time q ∧ time q < s} = (∅ : Set Ω) := by
      ext q
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hq
      linarith [hq.1, hq.2]
    unfold actualTemporalMiddle
    rw [hEmpty, setIntegral_empty]

private theorem actualTemporalTail_continuous_right
    {Ω : Type u} [MeasurableSpace Ω] {F : Type v} [NormedAddCommGroup F]
    {μ : Measure Ω} {time : Ω → ℝ} (htime : Measurable time)
    (hNull : ∀ r : ℝ, μ {q | time q = r} = 0) (b₀ : Lp F 2 μ) :
    Continuous (fun r : ℝ => actualTemporalTail time b₀ r) := by
  obtain ⟨hbInt, _⟩ := lp_two_norm_sq_integrable_and_integral b₀
  rw [continuous_iff_continuousAt]
  intro r₀
  let G : ℝ → Ω → ℝ := fun r q => {q | r ≤ time q}.indicator (fun q => ‖b₀ q‖ ^ 2) q
  have hTailEq : ∀ r : ℝ, actualTemporalTail time b₀ r = ∫ q, G r q ∂μ := fun r =>
    (integral_indicator (htime measurableSet_Ici)).symm
  have hGmeas : ∀ r : ℝ, AEStronglyMeasurable (G r) μ := fun r =>
    hbInt.aestronglyMeasurable.indicator (htime measurableSet_Ici)
  have hGbound : ∀ r : ℝ, ∀ q : Ω, ‖G r q‖ ≤ ‖b₀ q‖ ^ 2 := by
    intro r q
    by_cases hq : r ≤ time q
    · have hMem : q ∈ {q | r ≤ time q} := hq
      have hEq : G r q = ‖b₀ q‖ ^ 2 := Set.indicator_of_mem hMem (fun q => ‖b₀ q‖ ^ 2)
      rw [hEq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · simp [G, hq]
  have hNe : ∀ᵐ q ∂μ, time q ≠ r₀ := by
    rw [ae_iff]
    simpa only [Classical.not_not] using hNull r₀
  have hLim : ∀ᵐ q ∂μ, Tendsto (fun r => G r q) (𝓝 r₀) (𝓝 (G r₀ q)) := by
    filter_upwards [hNe] with q hq
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [isOpen_Ioi.mem_nhds hlt] with r hr
      have h1 : ¬ r ≤ time q := not_le.mpr hr
      have h2 : ¬ r₀ ≤ time q := not_le.mpr hlt
      simp [G, h1, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [isOpen_Iio.mem_nhds hgt] with r hr
      have h1 : r ≤ time q := le_of_lt hr
      have h2 : r₀ ≤ time q := le_of_lt hgt
      simp [G, h1, h2]
  have hTendsto : Tendsto (fun r => ∫ q, G r q ∂μ) (𝓝 r₀) (𝓝 (∫ q, G r₀ q ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun q => ‖b₀ q‖ ^ 2)
      (Eventually.of_forall hGmeas)
      (Eventually.of_forall fun r => Eventually.of_forall (hGbound r))
      hbInt hLim
  rw [ContinuousAt]
  simpa only [hTailEq] using hTendsto

theorem the_same_physical_curvature_has_joint_moving_window_energy :
∀ (Ω : Type u) [MeasurableSpace Ω] (F : Type v) [NormedAddCommGroup F]
    (μ : Measure Ω) (time : Ω → ℝ),
    Measurable time → (∀ r : ℝ, μ {q | time q = r} = 0) →
    ∀ (X : Type w) [TopologicalSpace X] (b : X → Lp F 2 μ),
      Continuous b →
      Continuous (fun x : X × ℝ => actualTemporalTail time (b x.1) x.2) ∧
      Continuous (fun x : X × (ℝ × ℝ) =>
        actualTemporalMiddle time (b x.1) x.2.1 x.2.2) := by
  intro Ω _ F _ μ time htime hNull X _ b hb
  have hTailCont : Continuous (fun x : X × ℝ => actualTemporalTail time (b x.1) x.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, r₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let g : X → ℝ := fun x => (‖b x‖ + ‖b x₀‖) * ‖b x - b x₀‖
    have hgCont : Continuous g :=
      (hb.norm.add continuous_const).mul (hb.sub continuous_const).norm
    have hg0 : g x₀ < ε / 2 := by
      have h0 : g x₀ = 0 := by simp [g]
      rw [h0]
      exact half_pos hε
    have hU_nhds : g ⁻¹' Iio (ε / 2) ∈ 𝓝 x₀ :=
      (isOpen_Iio.preimage hgCont).mem_nhds hg0
    have hV_nhds :
        {r : ℝ | dist (actualTemporalTail time (b x₀) r)
          (actualTemporalTail time (b x₀) r₀) < ε / 2} ∈ 𝓝 r₀ :=
      Metric.tendsto_nhds.mp (actualTemporalTail_continuous_right htime hNull (b x₀)).continuousAt
        (ε / 2) (half_pos hε)
    refine Filter.mem_of_superset (prod_mem_nhds hU_nhds hV_nhds) ?_
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    have h1 :
        |actualTemporalTail time (b x) r - actualTemporalTail time (b x₀) r| ≤ g x :=
      lp_two_setIntegral_norm_sq_diff_le {q | r ≤ time q} (b x) (b x₀)
    have h2 :
        |actualTemporalTail time (b x₀) r - actualTemporalTail time (b x₀) r₀| < ε / 2 := by
      have hr' : dist (actualTemporalTail time (b x₀) r)
          (actualTemporalTail time (b x₀) r₀) < ε / 2 := hr
      rwa [Real.dist_eq] at hr'
    have hTri :
        |actualTemporalTail time (b x) r - actualTemporalTail time (b x₀) r₀| ≤
          |actualTemporalTail time (b x) r - actualTemporalTail time (b x₀) r| +
            |actualTemporalTail time (b x₀) r - actualTemporalTail time (b x₀) r₀| :=
      abs_sub_le _ _ _
    have hxLt : g x < ε / 2 := hx
    change dist (actualTemporalTail time (b x) r) (actualTemporalTail time (b x₀) r₀) < ε
    rw [Real.dist_eq]
    linarith
  refine ⟨hTailCont, ?_⟩
  have hMidEq :
      (fun x : X × (ℝ × ℝ) => actualTemporalMiddle time (b x.1) x.2.1 x.2.2) =
        fun x : X × (ℝ × ℝ) =>
          actualTemporalTail time (b x.1) x.2.1 -
            actualTemporalTail time (b x.1) (max x.2.1 x.2.2) := by
    funext x
    exact actualTemporalMiddle_eq_tail_sub_tail_max htime (b x.1) x.2.1 x.2.2
  rw [hMidEq]
  have h1 : Continuous (fun x : X × (ℝ × ℝ) => actualTemporalTail time (b x.1) x.2.1) :=
    hTailCont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 :
      Continuous (fun x : X × (ℝ × ℝ) => actualTemporalTail time (b x.1) (max x.2.1 x.2.2)) :=
    hTailCont.comp
      (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).max (continuous_snd.comp continuous_snd)))
  exact h1.sub h2

theorem the_actual_strict_bracket_has_its_continuous_unique_marker :
∀ (X : Type w) [TopologicalSpace X] (J : X → ℝ → ℝ) (j₀ a b : ℝ),
    a < b → Continuous (fun p : X × ℝ => J p.1 p.2) →
    (∀ x, StrictAntiOn (J x) (Icc a b)) →
    let U : Set X := {x | j₀ < J x a ∧ J x b < j₀}
    IsOpen U ∧
    ∃ L : U → ℝ, Continuous L ∧
      (∀ x : U, L x ∈ Ioo a b ∧ J x (L x) = j₀ ∧
        ∀ r ∈ Icc a b, J x r = j₀ → r = L x) ∧
      ∀ (x y : U) (κ K : ℝ), 0 < κ → 0 ≤ K →
        (∀ r ∈ Icc a b, κ * |r - L x| ≤ |J x r - j₀|) →
        (∀ r ∈ Icc a b, |J x r - J y r| ≤ K) →
        κ * |L y - L x| ≤ K := by
  intro X _ J j₀ a b hab hJ hAnti
  dsimp only
  let U : Set X := {x | j₀ < J x a ∧ J x b < j₀}
  have hJaCont : Continuous (fun x : X => J x a) :=
    hJ.comp (continuous_id.prodMk continuous_const)
  have hJbCont : Continuous (fun x : X => J x b) :=
    hJ.comp (continuous_id.prodMk continuous_const)
  have hUopen : IsOpen U :=
    (isOpen_Ioi.preimage hJaCont).inter (isOpen_Iio.preimage hJbCont)
  have hEx : ∀ x : U, ∃ r ∈ Ioo a b, J x.1 r = j₀ := by
    intro x
    have hContR : ContinuousOn (J x.1) (Icc a b) :=
      (hJ.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hMem : j₀ ∈ J x.1 '' Icc a b :=
      intermediate_value_Icc' hab.le hContR ⟨x.2.2.le, x.2.1.le⟩
    obtain ⟨r, hrIcc, hJr⟩ := hMem
    refine ⟨r, ⟨?_, ?_⟩, hJr⟩
    · refine lt_of_le_of_ne hrIcc.1 ?_
      intro hEq
      have : J x.1 a = j₀ := by rwa [hEq]
      linarith [x.2.1]
    · refine lt_of_le_of_ne hrIcc.2 ?_
      intro hEq
      have : J x.1 b = j₀ := by rwa [← hEq]
      linarith [x.2.2]
  let L : U → ℝ := fun x => Classical.choose (hEx x)
  have hLmem : ∀ x : U, L x ∈ Ioo a b := fun x => (Classical.choose_spec (hEx x)).1
  have hLval : ∀ x : U, J x.1 (L x) = j₀ := fun x => (Classical.choose_spec (hEx x)).2
  have hLuniq : ∀ x : U, ∀ r ∈ Icc a b, J x.1 r = j₀ → r = L x := by
    intro x r hrIcc hJr
    have hLxIcc : L x ∈ Icc a b := Ioo_subset_Icc_self (hLmem x)
    exact (hAnti x.1).injOn hrIcc hLxIcc (hJr.trans (hLval x).symm)
  have hLcont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let r₀ : ℝ := L x₀
    have hr₀ : r₀ ∈ Ioo a b := hLmem x₀
    let r₁ : ℝ := (max a (r₀ - ε) + r₀) / 2
    let r₂ : ℝ := (r₀ + min b (r₀ + ε)) / 2
    have hMaxLt : max a (r₀ - ε) < r₀ := max_lt hr₀.1 (by linarith)
    have hLtMin : r₀ < min b (r₀ + ε) := lt_min hr₀.2 (by linarith)
    have hr₁Icc : r₁ ∈ Icc a b := by
      have haLe : a ≤ max a (r₀ - ε) := le_max_left _ _
      constructor <;> dsimp only [r₁] <;> linarith [hr₀.1, hr₀.2]
    have hr₂Icc : r₂ ∈ Icc a b := by
      have hbLe : min b (r₀ + ε) ≤ b := min_le_left _ _
      constructor <;> dsimp only [r₂] <;> linarith [hr₀.1, hr₀.2]
    have hr₁Lt : r₁ < r₀ := by dsimp only [r₁]; linarith
    have hr₀Lt : r₀ < r₂ := by dsimp only [r₂]; linarith
    have hr₁Gt : r₀ - ε < r₁ := by
      have hLe : r₀ - ε ≤ max a (r₀ - ε) := le_max_right _ _
      dsimp only [r₁]; linarith
    have hr₂Lt : r₂ < r₀ + ε := by
      have hLe : min b (r₀ + ε) ≤ r₀ + ε := min_le_right _ _
      dsimp only [r₂]; linarith
    have hr₀Icc : r₀ ∈ Icc a b := Ioo_subset_Icc_self hr₀
    have hJ1 : j₀ < J x₀.1 r₁ := by
      rw [← hLval x₀]
      exact hAnti x₀.1 hr₁Icc hr₀Icc hr₁Lt
    have hJ2 : J x₀.1 r₂ < j₀ := by
      rw [← hLval x₀]
      exact hAnti x₀.1 hr₀Icc hr₂Icc hr₀Lt
    have hCont1 : Continuous (fun x : U => J x.1 r₁) :=
      hJ.comp (continuous_subtype_val.prodMk continuous_const)
    have hCont2 : Continuous (fun x : U => J x.1 r₂) :=
      hJ.comp (continuous_subtype_val.prodMk continuous_const)
    have hWopen : IsOpen {x : U | j₀ < J x.1 r₁ ∧ J x.1 r₂ < j₀} :=
      (isOpen_Ioi.preimage hCont1).inter (isOpen_Iio.preimage hCont2)
    refine Filter.mem_of_superset (hWopen.mem_nhds ⟨hJ1, hJ2⟩) ?_
    intro x hx
    have hLxIcc : L x ∈ Icc a b := Ioo_subset_Icc_self (hLmem x)
    have hr₁Lx : r₁ < L x := by
      by_contra hLe
      have hLe' : L x ≤ r₁ := not_lt.mp hLe
      have hAntiLe : J x.1 r₁ ≤ J x.1 (L x) := (hAnti x.1).antitoneOn hLxIcc hr₁Icc hLe'
      rw [hLval x] at hAntiLe
      linarith [hx.1]
    have hLxr₂ : L x < r₂ := by
      by_contra hLe
      have hLe' : r₂ ≤ L x := not_lt.mp hLe
      have hAntiLe : J x.1 (L x) ≤ J x.1 r₂ := (hAnti x.1).antitoneOn hr₂Icc hLxIcc hLe'
      rw [hLval x] at hAntiLe
      linarith [hx.2]
    change dist (L x) (L x₀) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨hUopen, L, hLcont, fun x => ⟨hLmem x, hLval x, hLuniq x⟩, ?_⟩
  intro x y κ K _ _ hLower hDiff
  have hLyIcc : L y ∈ Icc a b := Ioo_subset_Icc_self (hLmem y)
  have h1 : κ * |L y - L x| ≤ |J x.1 (L y) - j₀| := hLower (L y) hLyIcc
  have h2 : |J x.1 (L y) - j₀| = |J x.1 (L y) - J y.1 (L y)| := by rw [hLval y]
  have h3 : |J x.1 (L y) - J y.1 (L y)| ≤ K := hDiff (L y) hLyIcc
  linarith

private theorem isOpenMap_prodMap_id
    {X : Type w} {M : Type z} [TopologicalSpace X] [TopologicalSpace M]
    {q : X → M} (hqOpen : IsOpenMap q) :
    IsOpenMap (Prod.map q (id : ℝ → ℝ)) := by
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨⟨x, r⟩, hxrW, rfl⟩
  obtain ⟨U, V, hUopen, hVopen, hxU, hrV, hUV⟩ := isOpen_prod_iff.mp hW x r hxrW
  refine ⟨(q '' U) ×ˢ V, ?_, (hqOpen U hUopen).prod hVopen, ⟨⟨x, hxU, rfl⟩, hrV⟩⟩
  rintro ⟨m, s⟩ ⟨⟨x', hx'U, rfl⟩, hsV⟩
  exact ⟨(x', s), hUV ⟨hx'U, hsV⟩, rfl⟩

theorem the_same_energy_and_strict_open_descend_to_the_original_quotient :
∀ (X : Type w) (M : Type z) [TopologicalSpace X] [TopologicalSpace M]
    (q : X → M) (U : Set X) (J : X → ℝ → ℝ),
    Continuous q → IsOpenMap q → Function.Surjective q →
    IsOpen U → (∀ x y, q x = q y → (x ∈ U ↔ y ∈ U)) →
    Continuous (fun p : X × ℝ => J p.1 p.2) →
    (∀ x y, q x = q y → ∀ r, J x r = J y r) →
    IsOpen (q '' U) ∧ q ⁻¹' (q '' U) = U ∧
      ∃ Jq : M → ℝ → ℝ, Continuous (fun p : M × ℝ => Jq p.1 p.2) ∧
        ∀ x r, Jq (q x) r = J x r := by
  intro X M _ _ q U J _ hqOpen hqSurj hUopen hUsat hJcont hJinv
  refine ⟨hqOpen U hUopen, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hyU, hqy⟩
      exact (hUsat y x hqy).mp hyU
    · intro hxU
      exact ⟨x, hxU, rfl⟩
  · let Jq : M → ℝ → ℝ := fun m r => J (Classical.choose (hqSurj m)) r
    have hJqEq : ∀ x r, Jq (q x) r = J x r := fun x r =>
      hJinv (Classical.choose (hqSurj (q x))) x (Classical.choose_spec (hqSurj (q x))) r
    have hJqCont : Continuous (fun p : M × ℝ => Jq p.1 p.2) := by
      rw [continuous_def]
      intro W hW
      let φ : X × ℝ → M × ℝ := Prod.map q id
      have hφSurj : Function.Surjective φ := hqSurj.prodMap Function.surjective_id
      have hφOpen : IsOpenMap φ := isOpenMap_prodMap_id hqOpen
      have hComp :
          φ ⁻¹' ((fun p : M × ℝ => Jq p.1 p.2) ⁻¹' W) =
            (fun p : X × ℝ => J p.1 p.2) ⁻¹' W := by
        ext ⟨x, r⟩
        change Jq (q x) r ∈ W ↔ J x r ∈ W
        rw [hJqEq x r]
      have hPreOpen : IsOpen (φ ⁻¹' ((fun p : M × ℝ => Jq p.1 p.2) ⁻¹' W)) := by
        rw [hComp]
        exact hW.preimage hJcont
      rw [← Set.image_preimage_eq ((fun p : M × ℝ => Jq p.1 p.2) ⁻¹' W) hφSurj]
      exact hφOpen _ hPreOpen
    exact ⟨Jq, hJqCont, hJqEq⟩

private theorem isOpen_originalRankedStrictWindow_preimage
    {X : Type w} [TopologicalSpace X]
    (label : X → ℕ → Prop) (middle : X → ℝ) (high : ℕ → X → ℝ) (length : X → ℝ)
    (hLabelOpen : ∀ n, IsOpen {x | label x n})
    (hMiddle : Continuous middle) (hHigh : ∀ i, Continuous (high i)) (hLength : Continuous length)
    (ε R : ℝ) (n : ℕ) :
    IsOpen {x | label x n ∧ middle x < ε ∧ (∀ i < n, high i x < ε) ∧ R < length x} := by
  have hHighOpen : ∀ m : ℕ, IsOpen {x | ∀ i < m, high i x < ε} := by
    intro m
    induction m with
    | zero =>
      have hUniv : {x : X | ∀ i < 0, high i x < ε} = Set.univ := by
        ext x
        simp
      rw [hUniv]
      exact isOpen_univ
    | succ k ih =>
      have hInter :
          {x : X | ∀ i < k + 1, high i x < ε} =
            {x : X | ∀ i < k, high i x < ε} ∩ {x : X | high k x < ε} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩
        · rintro ⟨hk, hlast⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hk i hlt
          · exact hlast
      rw [hInter]
      exact ih.inter (isOpen_Iio.preimage (hHigh k))
  have hSetEq :
      {x : X | label x n ∧ middle x < ε ∧ (∀ i < n, high i x < ε) ∧ R < length x} =
        {x | label x n} ∩ ({x | middle x < ε} ∩
          ({x | ∀ i < n, high i x < ε} ∩ {x | R < length x})) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
  rw [hSetEq]
  exact (hLabelOpen n).inter
    ((isOpen_Iio.preimage hMiddle).inter
      ((hHighOpen n).inter (isOpen_Ioi.preimage hLength)))

private theorem originalRankedStrictWindow_mono
    {X : Type w} {M : Type z}
    (q : X → M) (label : X → ℕ → Prop) (middle : X → ℝ) (high : ℕ → X → ℝ) (length : X → ℝ)
    (hLabelMono : ∀ x i j, i ≤ j → label x j → label x i)
    {ε₁ ε₂ R₁ R₂ : ℝ} {n₁ n₂ : ℕ}
    (hε : ε₁ ≤ ε₂) (hR : R₂ ≤ R₁) (hn : n₂ ≤ n₁) :
    originalRankedStrictWindow q label middle high length ε₁ R₁ n₁ ⊆
      originalRankedStrictWindow q label middle high length ε₂ R₂ n₂ := by
  refine Set.image_mono ?_
  intro x hx
  exact ⟨hLabelMono x n₂ n₁ hn hx.1, lt_of_lt_of_le hx.2.1 hε,
    fun i hi => lt_of_lt_of_le (hx.2.2.1 i (lt_of_lt_of_le hi hn)) hε,
    lt_of_le_of_lt hR hx.2.2.2⟩

theorem the_actual_ranked_strict_tests_give_a_nested_cofinal_open_family :
∀ (X : Type w) (M : Type z) [TopologicalSpace X] [TopologicalSpace M]
    (q : X → M) (label : X → ℕ → Prop) (middle : X → ℝ)
    (high : ℕ → X → ℝ) (length : X → ℝ),
    IsOpenMap q → (∀ n, IsOpen {x | label x n}) →
    (∀ x i j, i ≤ j → label x j → label x i) →
    Continuous middle → (∀ i, Continuous (high i)) → Continuous length →
    let ε : ℕ → ℝ := fun n => (1 + (n : ℝ))⁻¹
    let V : ℕ → Set M := fun n =>
      originalRankedStrictWindow q label middle high length (ε n) n n
    (∀ n, IsOpen (V n)) ∧ Antitone V ∧
      (∀ (δ R : ℝ) (m : ℕ), 0 < δ →
        ∃ n, V n ⊆ originalRankedStrictWindow q label middle high length δ R m) ∧
      (∀ n, V n = originalRankedStrictWindow q label middle high length (ε n) n n) := by
  intro X M _ _ q label middle high length hqOpen hLabelOpen hLabelMono hMiddle hHigh hLength
  dsimp only
  let ε : ℕ → ℝ := fun n => (1 + (n : ℝ))⁻¹
  let V : ℕ → Set M := fun n =>
    originalRankedStrictWindow q label middle high length (ε n) n n
  refine ⟨?_, ?_, ?_, fun _ => rfl⟩
  · intro n
    exact hqOpen _ (isOpen_originalRankedStrictWindow_preimage label middle high length
      hLabelOpen hMiddle hHigh hLength (ε n) n n)
  · intro i j hij
    have hεLe : ε j ≤ ε i := by
      have hiPos : (0 : ℝ) < 1 + (i : ℝ) := by positivity
      have hCast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      exact inv_anti₀ hiPos (by linarith)
    exact originalRankedStrictWindow_mono q label middle high length hLabelMono
      hεLe (Nat.cast_le.mpr hij) hij
  · intro δ R m hδ
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge δ⁻¹
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge R
    let n : ℕ := max (max n₁ n₂) m
    refine ⟨n, originalRankedStrictWindow_mono q label middle high length hLabelMono ?_ ?_ ?_⟩
    · have hn₁n : (n₁ : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr ((le_max_left n₁ n₂).trans (le_max_left _ m))
      have hInvLe : δ⁻¹ ≤ 1 + (n : ℝ) := by linarith
      exact inv_le_of_inv_le₀ hδ hInvLe
    · have hn₂n : (n₂ : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr ((le_max_right n₁ n₂).trans (le_max_left _ m))
      linarith
    · exact le_max_right _ m

theorem the_same_ranked_extraction_windows_supply_the_actual_boundary_chart :
∀ (X : Type u) (M : Type w) (P : Type z)
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ),
    IsOpenMap q → 0 < c →
    (∀ p n, IsOpen {x | label p x n}) →
    (∀ p x i j, i ≤ j → label p x j → label p x i) →
    (∀ p, Continuous (middle p)) → (∀ p i, Continuous (high p i)) →
    (∀ p, Continuous (length p)) →
    let ε : ℕ → ℝ := fun n => (1 + (n : ℝ))⁻¹
    let V : P → ℕ → Set M := fun p n =>
      originalRankedStrictWindow q (label p) (middle p) (high p) (length p) (ε n) n n
    (∀ p, Topology.IsOpenEmbedding (fun T : Ioi (T₀ p) => γ p T.val)) →
    (∀ p n, ∃ T > T₀ p, ∀ t > T, γ p t ∈ V p n) →
    (∀ p T, T₀ p < T → ∃ n, V p n ⊆ γ p '' Ioi T) →
    (∀ (x : M) (p : P), ∃ (U : Set M) (n : ℕ), IsOpen U ∧ x ∈ U ∧ Disjoint U (V p n)) →
    (∀ p q : P, p ≠ q → ∃ i j : ℕ, Disjoint (V p i) (V q j)) →
    ∃ t : TopologicalSpace (M ⊕ P),
      letI : TopologicalSpace (M ⊕ P) := t
      (∀ U : Set (M ⊕ P), IsOpen U ↔
        OriginalASDLongNeckGivesItsActualCollar.originalExtractionOpen V U) ∧
      T2Space (M ⊕ P) ∧
      Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) ∧
      (∀ p : P, ∃ e : OpenPartialHomeomorph (M ⊕ P) NNReal,
        e.source = OriginalASDLongNeckGivesItsActualCollar.originalCollarSource (γ p) p (T₀ p) ∧
        e.target = Iio (OriginalASDLongNeckGivesItsActualCollar.originalCollarCoordinate c (T₀ p)) ∧
        e (Sum.inr p) = 0 ∧
        ∀ T > T₀ p, e (Sum.inl (γ p T)) =
          OriginalASDLongNeckGivesItsActualCollar.originalCollarCoordinate c T) := by
  intro X M P _ _ _ q label middle high length T₀ γ c
    hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength
    ε V hγEmb hCofinal1 hCofinal2 hSepMP hSepPP
  have hWin := fun p : P =>
    the_actual_ranked_strict_tests_give_a_nested_cofinal_open_family
      X M q (label p) (middle p) (high p) (length p)
      hqOpen (hLabelOpen p) (hLabelMono p) (hMiddle p) (hHigh p) (hLength p)
  have hVopen : ∀ p n, IsOpen (V p n) := fun p n => (hWin p).1 n
  have hVinter : ∀ p i j, ∃ k, V p k ⊆ V p i ∩ V p j := fun p i j =>
    ⟨max i j, Set.subset_inter ((hWin p).2.1 (le_max_left i j)) ((hWin p).2.1 (le_max_right i j))⟩
  exact OriginalASDLongNeckGivesItsActualCollar.the_actual_extraction_windows_supply_the_same_original_open_collar
    M P V T₀ γ c hc hVopen hVinter hγEmb hCofinal1 hCofinal2 hSepMP hSepPP

end KnotHolonomy.ProofExecution20261113.OriginalASDStrictWindowsGiveItsActualExtractionBasis
