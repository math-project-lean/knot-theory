import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonWeakOneOne
import KnotHolonomy.ProofExecution20261113.FourCoordinatePowerTailMoments
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongBelowTwo

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B345:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ebb040fae25d_B345_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B345" then
    IO.FS.withFile "B345_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume

private abbrev L2Real := Lp ℝ 2 μ

private abbrev tailConstant : ℝ :=
  ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * μ.real (Metric.ball (0 : E4) 1))

private abbrev mass (f : E4 → ℝ) : ℝ := ∫ x : E4, |f x| ∂μ

private abbrev level (f : E4 → ℝ) (t : ℝ) : Set E4 := {x : E4 | t < |f x|}

private theorem tailConstant_nonneg : 0 ≤ tailConstant := by
  have hBall : 0 ≤ μ.real (Metric.ball (0 : E4) 1) := ENNReal.toReal_nonneg
  unfold tailConstant
  positivity

private abbrev weakConstant : ℝ := 689 + 4 * tailConstant

private theorem weakConstant_nonneg : 0 ≤ weakConstant := by
  unfold weakConstant
  linarith [tailConstant_nonneg]

private abbrev moment (p : ℝ) (v : E4 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E4, ENNReal.ofReal (|v x| ^ p) ∂μ

private abbrev highMoment (v : E4 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E4, if t < |v x| then ENNReal.ofReal |v x| else 0 ∂μ

private abbrev lowMoment (v : E4 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E4, if |v x| ≤ t then ENNReal.ofReal (|v x| ^ (2 : ℕ)) else 0 ∂μ

private abbrev WeakBound (T : L2Real →L[ℝ] L2Real) : Prop :=
  ∀ w : L2Real, Integrable (fun x : E4 => w x) μ → ∀ s : ℝ, 0 < s →
    μ (level (fun x : E4 => T w x) s) ≤ ENNReal.ofReal (weakConstant * (mass w / s))

private theorem markov_real_strict (ν : Measure E4) (p : E4 → ℝ)
    (hp : Integrable p ν) (hNonneg : ∀ x, 0 ≤ p x) (s : ℝ) (hs : 0 < s) :
    ν {x : E4 | s < p x} ≤ ENNReal.ofReal ((∫ x : E4, p x ∂ν) / s) := by
  have hOfMeas : AEMeasurable (fun x : E4 => ENNReal.ofReal (p x)) ν :=
    hp.aemeasurable.ennreal_ofReal
  have hNonzero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  calc
    _ ≤ ν {x : E4 | ENNReal.ofReal s ≤ ENNReal.ofReal (p x)} :=
      measure_mono (fun _ hx => ENNReal.ofReal_le_ofReal (le_of_lt hx))
    _ ≤ (∫⁻ x : E4, ENNReal.ofReal (p x) ∂ν) / ENNReal.ofReal s :=
      meas_ge_le_lintegral_div hOfMeas hNonzero ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall hNonneg),
        ENNReal.ofReal_div_of_pos hs]

private theorem l2_norm_sq (v : L2Real) (p : E4 → ℝ)
    (hp : (fun x : E4 => v x) =ᵐ[μ] p) :
    ‖v‖ ^ 2 = ∫ x : E4, |p x| ^ 2 ∂μ := by
  calc
    _ = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
    _ = ∫ x : E4, inner ℝ (v x) (v x) ∂μ := MeasureTheory.L2.inner_def v v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      change v x = p x at hx
      rw [hx, Real.inner_apply, sq_abs, pow_two]

private theorem l2_level_bound (v : L2Real) (s : ℝ) (hs : 0 < s) :
    μ (level (fun x : E4 => v x) s) ≤ ENNReal.ofReal (‖v‖ ^ 2 / s ^ 2) := by
  have hIntegrable : Integrable (fun x : E4 => |v x| ^ 2) μ := by
    simpa only [sq_abs] using (Lp.memLp v).integrable_sq
  have hSub : level (fun x : E4 => v x) s ⊆ {x : E4 | s ^ 2 < |v x| ^ 2} :=
    fun x hx => (sq_lt_sq₀ hs.le (abs_nonneg (v x))).mpr hx
  have hNorm := l2_norm_sq v (fun x : E4 => v x) Filter.EventuallyEq.rfl
  calc
    _ ≤ μ {x : E4 | s ^ 2 < |v x| ^ 2} := measure_mono hSub
    _ ≤ ENNReal.ofReal ((∫ x : E4, |v x| ^ 2 ∂μ) / s ^ 2) :=
      markov_real_strict μ _ hIntegrable (fun x => sq_nonneg (|v x|)) _ (pow_pos hs _)
    _ = _ := by rw [← hNorm]



private theorem measure_add_level (T : L2Real →L[ℝ] L2Real) (f a b : L2Real)
    (hSum : f = a + b) (t : ℝ) :
    μ (level (fun x : E4 => T f x) t) ≤
      μ (level (fun x : E4 => T a x) (t / 2)) + μ (level (fun x : E4 => T b x) (t / 2)) := by
  have hAdd : T f = T a + T b := by rw [hSum, map_add]
  have hAE : (fun x : E4 => T f x) =ᵐ[μ] (fun x => T a x + T b x) := by
    rw [hAdd]
    exact Lp.coeFn_add (T a) (T b)
  have hInside : level (fun x : E4 => T f x) t ≤ᵐ[μ]
      (level (fun x : E4 => T a x) (t / 2) ∪ level (fun x : E4 => T b x) (t / 2)) := by
    filter_upwards [hAE] with x hx
    intro hLevel
    change t < |T f x| at hLevel
    change T f x = T a x + T b x at hx
    change t / 2 < |T a x| ∨ t / 2 < |T b x|
    by_cases ha : t / 2 < |T a x|
    · exact Or.inl ha
    · have hTriangle : |T f x| ≤ |T a x| + |T b x| := by
        rw [hx]
        exact abs_add_le _ _
      exact Or.inr (by linarith [le_of_not_gt ha])
  exact (measure_mono_ae hInside).trans (measure_union_le _ _)

private theorem truncation_bound (T : L2Real →L[ℝ] L2Real)
    (hT : ‖T‖ ≤ 1) (hWeak : WeakBound T) (f : L2Real) (t : ℝ) (ht : 0 < t) :
    μ (level (fun x : E4 => T f x) t) ≤
      ENNReal.ofReal (2 * weakConstant / t) * highMoment f t +
        ENNReal.ofReal (4 / t ^ 2) * lowMoment f t := by
  classical
  let hiSet : Set E4 := {x | t < |f x|}
  let loSet : Set E4 := {x | |f x| ≤ t}
  let hi : E4 → ℝ := hiSet.indicator f
  let lo : E4 → ℝ := loSet.indicator f
  have hAbs : Measurable (fun x : E4 => |f x|) :=
    continuous_abs.measurable.comp (Lp.stronglyMeasurable f).measurable
  have hHiMeas : MeasurableSet hiSet := measurableSet_lt measurable_const hAbs
  have hLoMeas : MeasurableSet loSet := measurableSet_le hAbs measurable_const
  have hHiLp : MemLp hi 2 μ := MemLp.indicator hHiMeas (Lp.memLp f)
  have hLoLp : MemLp lo 2 μ := MemLp.indicator hLoMeas (Lp.memLp f)
  let a := hHiLp.toLp hi
  let b := hLoLp.toLp lo
  have ha : (fun x : E4 => a x) =ᵐ[μ] hi := hHiLp.coeFn_toLp
  have hb : (fun x : E4 => b x) =ᵐ[μ] lo := hLoLp.coeFn_toLp
  have hHiValue (x : E4) : hi x = if t < |f x| then f x else 0 := by
    by_cases hx : t < |f x|
    · rw [ite_eq_left hx]
      exact indicator_of_mem (show x ∈ hiSet from hx) f
    · rw [ite_eq_right hx]
      exact indicator_of_notMem (show x ∉ hiSet from hx) f
  have hLoValue (x : E4) : lo x = if |f x| ≤ t then f x else 0 := by
    by_cases hx : |f x| ≤ t
    · rw [ite_eq_left hx]
      exact indicator_of_mem (show x ∈ loSet from hx) f
    · rw [ite_eq_right hx]
      exact indicator_of_notMem (show x ∉ loSet from hx) f
  have hSum : f = a + b := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add a b, ha, hb] with x hadd hax hbx
    change (a + b) x = a x + b x at hadd
    change a x = hi x at hax
    change b x = lo x at hbx
    change f x = (a + b) x
    rw [hadd, hax, hbx, hHiValue, hLoValue]
    by_cases h : t < |f x|
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  have hHiInt : Integrable hi μ := by
    apply (hHiLp.integrable_sq.const_mul (1 / t)).mono' hHiLp.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖hi x‖ ≤ (1 / t) * hi x ^ 2
    rw [hHiValue, Real.norm_eq_abs]
    by_cases hx : t < |f x|
    · rw [ite_eq_left hx, div_mul_eq_mul_div, one_mul, le_div_iff₀ ht, ← sq_abs (f x)]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hx.le (abs_nonneg (f x))
    · simp [hx]
  have hHiMass : ENNReal.ofReal (mass a) = highMoment f t := by
    have hEq : mass a = ∫ x : E4, |hi x| ∂μ :=
      integral_congr_ae (ha.mono (fun x hx => congrArg abs hx))
    rw [hEq, ofReal_integral_eq_lintegral_ofReal hHiInt.abs
      (Eventually.of_forall (fun x => abs_nonneg (hi x)))]
    apply lintegral_congr
    intro x
    rw [hHiValue]
    by_cases hx : t < |f x| <;> simp [hx]
  have hLoInt : Integrable (fun x : E4 => |lo x| ^ 2) μ := by
    simpa only [sq_abs] using hLoLp.integrable_sq
  have hLoMass : ENNReal.ofReal (∫ x : E4, |lo x| ^ 2 ∂μ) = lowMoment f t := by
    rw [ofReal_integral_eq_lintegral_ofReal hLoInt
      (Eventually.of_forall (fun x => sq_nonneg |lo x|))]
    apply lintegral_congr
    intro x
    rw [hLoValue]
    by_cases hx : |f x| ≤ t <;> simp [hx]
  have hHigh :
      μ (level (fun x : E4 => T a x) (t / 2)) ≤
        ENNReal.ofReal (2 * weakConstant / t) * highMoment f t := by
    have hWeakAt := hWeak a (hHiInt.congr ha.symm) (t / 2) (by positivity)
    have hScale : weakConstant * (mass a / (t / 2)) =
        (2 * weakConstant / t) * mass a := by field_simp [ht.ne']
    rwa [hScale, ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num)
      weakConstant_nonneg) ht.le), hHiMass] at hWeakAt
  have hLow :
      μ (level (fun x : E4 => T b x) (t / 2)) ≤
        ENNReal.ofReal (4 / t ^ 2) * lowMoment f t := by
    have hNorm : ‖T b‖ ≤ ‖b‖ := calc
      _ ≤ ‖T‖ * ‖b‖ := T.le_opNorm b
      _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg b)
      _ = _ := one_mul _
    have hSquare := pow_le_pow_left₀ (norm_nonneg (T b)) hNorm 2
    have hScale (v : ℝ) : v / (t / 2) ^ 2 = (4 / t ^ 2) * v := by
      field_simp [ht.ne']
      ring
    calc
      _ ≤ ENNReal.ofReal (‖T b‖ ^ 2 / (t / 2) ^ 2) :=
        l2_level_bound (T b) (t / 2) (by positivity)
      _ ≤ ENNReal.ofReal (‖b‖ ^ 2 / (t / 2) ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hSquare (sq_nonneg _))
      _ = _ := by
        rw [l2_norm_sq b lo hb, hScale, ENNReal.ofReal_mul (by positivity), hLoMass]
  exact (measure_add_level T f a b hSum t).trans (add_le_add hHigh hLow)

run_cmd recordBoundary "ACTUAL_L2_TRUNCATION_AND_SPLIT_END"


private abbrev halfLine : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
private abbrev weight (p t : ℝ) : ℝ := p * t ^ (p - 1)

private theorem power_layer_cake (p : ℝ) (hp : 1 < p) (v : L2Real) :
    moment p v =
      ∫⁻ t : ℝ, μ (level (fun x : E4 => v x) t) * ENNReal.ofReal (weight p t) ∂halfLine := by
  have hp0 : 0 < p := by linarith
  have hCont : Continuous (weight p) :=
    continuous_const.mul (Real.continuous_rpow_const (by linarith))
  have hAbs : Measurable (fun x : E4 => |v x|) :=
    continuous_abs.measurable.comp (Lp.stronglyMeasurable v).measurable
  have hLayer := lintegral_comp_eq_lintegral_meas_lt_mul
    (f := fun x : E4 => |v x|) (g := weight p) μ
    (Eventually.of_forall (fun x => abs_nonneg (v x))) hAbs.aemeasurable
    (fun t _ => hCont.intervalIntegrable 0 t) (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact mul_nonneg hp0.le (Real.rpow_nonneg (le_of_lt ht) _))
  have hPrimitive (a : ℝ) : (∫ t in 0..a, weight p t) = a ^ p := by
    change (∫ t in 0..a, p * t ^ (p - 1)) = a ^ p
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow hp0.ne', sub_zero]
    field_simp [hp0.ne']
  calc
    _ = ∫⁻ x : E4, ENNReal.ofReal (∫ t in 0..|v x|, weight p t) ∂μ :=
      lintegral_congr (fun x => congrArg ENNReal.ofReal (hPrimitive |v x|).symm)
    _ = _ := hLayer

private theorem highMoment_measurable (v : E4 → ℝ) : Measurable (highMoment v) := by
  apply Antitone.measurable
  intro s t hst
  apply lintegral_mono
  intro x
  by_cases h : t < |v x|
  · simp [h, hst.trans_lt h]
  · simp [h]

private theorem positive_power_measurable (r : ℝ) :
    AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ r)) halfLine := by
  let e (t : ℝ) := ENNReal.ofReal (Real.exp (Real.log t * r))
  have hMeas : Measurable e :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Real.measurable_log.mul_const r))
  apply hMeas.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  exact congrArg ENNReal.ofReal (Real.rpow_def_of_pos ht r).symm

private abbrev highPower (p : ℝ) (v : E4 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (p - 2)) * highMoment v t

private abbrev lowPower (p : ℝ) (v : E4 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (p - 3)) * lowMoment v t

private theorem power_weight_truncation (p t : ℝ) (hp : 0 < p) (ht : 0 < t) (v : E4 → ℝ) :
    (ENNReal.ofReal (2 * weakConstant / t) * highMoment v t +
      ENNReal.ofReal (4 / t ^ 2) * lowMoment v t) * ENNReal.ofReal (weight p t) =
      ENNReal.ofReal (2 * p * weakConstant) * highPower p v t +
        ENNReal.ofReal (4 * p) * lowPower p v t := by
  have hPowHi : t ^ (p - 2) = t ^ (p - 1) / t := by
    rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
  have hPowLo : t ^ (p - 3) = t ^ (p - 1) / t ^ (2 : ℕ) := by
    rw [show p - 3 = (p - 1) - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
  have hHigh : (2 * weakConstant / t) * weight p t =
      (2 * p * weakConstant) * t ^ (p - 2) := by
    rw [hPowHi]
    unfold weight
    ring
  have hLow : (4 / t ^ 2) * weight p t =
      (4 * p) * t ^ (p - 3) := by
    rw [hPowLo]
    unfold weight
    ring
  have hW := weakConstant_nonneg
  have hA : 0 ≤ 2 * weakConstant / t := by positivity
  have hB : 0 ≤ 2 * p * weakConstant := by positivity
  simp only [add_mul]
  unfold highPower lowPower
  congr 1
  · rw [mul_right_comm, ← ENNReal.ofReal_mul hA, hHigh,
      ENNReal.ofReal_mul hB, mul_assoc]
  · rw [mul_right_comm, ← ENNReal.ofReal_mul (show 0 ≤ 4 / t ^ 2 by positivity), hLow,
      ENNReal.ofReal_mul (show 0 ≤ 4 * p by positivity), mul_assoc]

run_cmd recordBoundary "ACTUAL_LAYER_CAKE_AND_POWER_WEIGHTS_END"

private abbrev strongConstant (p : ℝ) : ℝ :=
  p * (2 * weakConstant / (p - 1) + 4 / (2 - p))

private theorem quantitative_bound (T : L2Real →L[ℝ] L2Real) (hT : ‖T‖ ≤ 1)
    (hWeak : WeakBound T) (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (f : L2Real) :
    moment p (T f) ≤ ENNReal.ofReal (strongConstant p) * moment p f := by
  have hp0 : 0 < p := by linarith
  have hMeasHi : AEMeasurable (highPower p f) halfLine :=
    (positive_power_measurable (p - 2)).mul (highMoment_measurable f).aemeasurable
  have hWeightedMeas : AEMeasurable
      (fun t : ℝ => ENNReal.ofReal (2 * p * weakConstant) * highPower p f t) halfLine :=
    aemeasurable_const.mul hMeasHi
  have hW := weakConstant_nonneg
  have hp1 : 0 < p - 1 := by linarith
  have hHiNonneg : 0 ≤ 2 * p * weakConstant := by positivity
  have hLoNonneg : 0 ≤ 4 * p := by positivity
  have hSumNonneg : 0 ≤ (2 * p * weakConstant) * (1 / (p - 1)) := by positivity
  have hSumNonneg' : 0 ≤ (4 * p) * (1 / (2 - p)) := by
    exact mul_nonneg hLoNonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hp2.le))
  have hCoeff : (2 * p * weakConstant) * (1 / (p - 1)) + (4 * p) * (1 / (2 - p)) =
      strongConstant p := by unfold strongConstant; ring
  obtain ⟨hHi, hLo⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinatePowerTailMoments.original_newton_interpolation_power_tail_moments
      p hp hp2 (fun x : E4 => f x) (Lp.stronglyMeasurable f).measurable
  change (∫⁻ t : ℝ, highPower p f t ∂halfLine) = _ at hHi
  change (∫⁻ t : ℝ, lowPower p f t ∂halfLine) = _ at hLo
  calc
    _ = ∫⁻ t : ℝ, μ (level (fun x : E4 => T f x) t) * ENNReal.ofReal (weight p t) ∂halfLine :=
      power_layer_cake p hp (T f)
    _ ≤ ∫⁻ t : ℝ, (ENNReal.ofReal (2 * p * weakConstant) * highPower p f t +
        ENNReal.ofReal (4 * p) * lowPower p f t) ∂halfLine := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      rw [← power_weight_truncation p t hp0 ht (fun x : E4 => f x)]
      gcongr
      exact truncation_bound T hT hWeak f t ht
    _ = _ := by
      rw [lintegral_add_left' hWeightedMeas (fun t : ℝ => ENNReal.ofReal (4 * p) * lowPower p f t),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hHi, hLo,
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hHiNonneg,
        ← ENNReal.ofReal_mul hLoNonneg, ← add_mul,
        ← ENNReal.ofReal_add hSumNonneg hSumNonneg', hCoeff]

private theorem strong_memLp (T : L2Real →L[ℝ] L2Real) (hT : ‖T‖ ≤ 1) (hWeak : WeakBound T)
    (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (f : L2Real)
    (hf : MemLp (fun x : E4 => f x) (ENNReal.ofReal p) μ) :
    MemLp (fun x : E4 => T f x) (ENNReal.ofReal p) μ ∧
      moment p (T f) ≤ ENNReal.ofReal (strongConstant p) * moment p f := by
  have hp0 : 0 < p := by linarith
  have hne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hFin : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBound := quantitative_bound T hT hWeak p hp hp2 f
  refine ⟨?_, hBound⟩
  have hInputInt : Integrable (fun x : E4 => |f x| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hf.integrable_norm_rpow hne hFin
  have hInputFinite : moment p f < ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun x => Real.rpow_nonneg (abs_nonneg (f x)) p))).mp hInputInt.2)
  have hOutputFinite : moment p (T f) < ⊤ :=
    hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInputFinite)
  have hOutMeas : AEStronglyMeasurable (fun x : E4 => |T f x| ^ p) μ :=
    ((Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_abs.measurable.comp (Lp.stronglyMeasurable (T f)).measurable)).aestronglyMeasurable
  have hOutputInt : Integrable (fun x : E4 => |T f x| ^ p) μ :=
    ⟨hOutMeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun x => Real.rpow_nonneg (abs_nonneg (T f x)) p))).mpr hOutputFinite⟩
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable (T f)) hne hFin).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hOutputInt

run_cmd recordBoundary "ACTUAL_TONELLI_MOMENTS_AND_STRONG_LP_END"

theorem original_newton_hessian_strong_below_two :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
      let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
      ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
        (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
          let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
          let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
          let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
          (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
        ∀ p : ℝ, 1 < p → p < 2 → ∀ f : H,
          MemLp (fun x : E4 => f x) (ENNReal.ofReal p) μ →
          MemLp (fun x : E4 => T f x) (ENNReal.ofReal p) μ ∧
          (∫⁻ x : E4, ENNReal.ofReal (|T f x| ^ p) ∂μ) ≤
            ENNReal.ofReal (p * (2 * (689 + 4 * C) / (p - 1) + 4 / (2 - p))) *
              ∫⁻ x : E4, ENNReal.ofReal (|f x| ^ p) ∂μ := by
  intro μ H A C i j
  obtain ⟨T, hNorm, hCore, hWeak⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonWeakOneOne.original_newton_hessian_weak_one_one i j
  refine ⟨T, hNorm, hCore, ?_⟩
  intro p hp hp2 f hf
  exact strong_memLp T hNorm hWeak p hp hp2 f hf

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongBelowTwo
