import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ENNReal Interval

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePowerTailMoments

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B343:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6d3af2b3a7fc_B343_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B343" then
    IO.FS.withFile "B343_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev volume4 : Measure E4 := volume
private abbrev halfLine : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)

private theorem tonelli_positive_weight (r : ℝ) (F : ℝ → E4 → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ t : ℝ, ENNReal.ofReal (t ^ r) * (∫⁻ x : E4, F t x ∂volume4) ∂halfLine) =
      ∫⁻ x : E4, (∫⁻ t : ℝ, ENNReal.ofReal (t ^ r) * F t x ∂halfLine) ∂volume4 := by
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (Real.log t * r))
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Real.measurable_log.mul_const r))
  have hAgree : (fun t : ℝ => ENNReal.ofReal (t ^ r)) =ᵐ[halfLine] w := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact congrArg ENNReal.ofReal (Real.rpow_def_of_pos ht r)
  have hSection (t : ℝ) : Measurable (F t) :=
    hF.comp (measurable_const.prodMk measurable_id : Measurable (fun x : E4 => (t, x)))
  have hJoint : Measurable (Function.uncurry (fun (t : ℝ) (x : E4) => w t * F t x)) :=
    (hw.comp measurable_fst).mul hF
  calc
    _ = ∫⁻ t : ℝ, (∫⁻ x : E4, w t * F t x ∂volume4) ∂halfLine := by
      apply lintegral_congr_ae
      filter_upwards [hAgree] with t ht
      change ENNReal.ofReal (t ^ r) = w t at ht
      rw [ht]
      exact (lintegral_const_mul (w t) (hSection t)).symm
    _ = ∫⁻ x : E4, (∫⁻ t : ℝ, w t * F t x ∂halfLine) ∂volume4 :=
      lintegral_lintegral_swap hJoint.aemeasurable
    _ = _ := lintegral_congr (fun x =>
      lintegral_congr_ae (hAgree.symm.mono (fun t ht => congrArg (fun y => y * F t x) ht)))

run_cmd recordBoundary "TONELLI_ACTUAL_POSITIVE_HALF_LINE_END"

private theorem upper_tail_section (p a : ℝ) (hp : 1 < p) (ha : 0 ≤ a) :
    (∫⁻ t : ℝ, ENNReal.ofReal (t ^ (p - 2)) *
      (if t < a then ENNReal.ofReal a else 0) ∂halfLine) =
      ENNReal.ofReal (1 / (p - 1)) * ENNReal.ofReal (a ^ p) := by
  by_cases ha0 : a = 0
  · simp [ha0, Real.zero_rpow (by linarith : p ≠ 0)]
  have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hExp : -1 < p - 2 := by linarith
  have hIndicator : (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) *
      (if t < a then ENNReal.ofReal a else 0)) =
      (Iio a).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal a) := by
    funext t
    by_cases ht : t < a
    · rw [ite_eq_left ht, Set.indicator_of_mem (mem_Iio.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_notMem (fun hm => ht (mem_Iio.mp hm)), mul_zero]
  have hDomain : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by
    ext t
    simp [and_comm]
  have hPowerInt : IntegrableOn (fun t : ℝ => t ^ (p - 2)) (Ioc 0 a) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hExp).1
  have hPowerNonneg :
      0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 a)] (fun t : ℝ => t ^ (p - 2)) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => Real.rpow_nonneg ht.1.le _)
  have hAntiderivative : (∫ t : ℝ in Ioc 0 a, t ^ (p - 2)) = a ^ (p - 1) / (p - 1) := by
    rw [← intervalIntegral.integral_of_le ha,
      integral_rpow (Or.inl hExp),
      show p - 2 + 1 = p - 1 by ring,
      Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
  have hLin : (∫⁻ t : ℝ in Ioc 0 a, ENNReal.ofReal (t ^ (p - 2))) =
      ENNReal.ofReal (a ^ (p - 1) / (p - 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hPowerInt hPowerNonneg, hAntiderivative]
  have hPower : a ^ (p - 1) * a = a ^ p := by
    calc
      _ = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((p - 1) + 1) := (Real.rpow_add haPos _ _).symm
      _ = _ := by rw [show p - 1 + 1 = p by ring]
  have hCoef : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (sub_nonneg.mpr hp.le)
  rw [hIndicator, lintegral_indicator measurableSet_Iio]
  change (∫⁻ t : ℝ, ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal a
    ∂halfLine.restrict (Iio a)) = _
  rw [show halfLine.restrict (Iio a) = (volume : Measure ℝ).restrict (Ioc 0 a) by
    unfold halfLine
    rw [Measure.restrict_restrict measurableSet_Iio, hDomain, restrict_Ioo_eq_restrict_Ioc] ]
  calc
    _ = (∫⁻ t : ℝ in Ioc 0 a, ENNReal.ofReal (t ^ (p - 2))) * ENNReal.ofReal a :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((a ^ (p - 1) / (p - 1)) * a) := by
      rw [hLin, ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha _) (by linarith))]
    _ = _ := by
      rw [show (a ^ (p - 1) / (p - 1)) * a =
        (1 / (p - 1)) * (a ^ (p - 1) * a) by ring, hPower, ENNReal.ofReal_mul hCoef]

run_cmd recordBoundary "HIGH_TAIL_EXACT_ZERO_TO_HEIGHT_POWER_END"

private theorem lower_tail_section (p a : ℝ) (hp : 1 < p) (hp2 : p < 2) (ha : 0 ≤ a) :
    (∫⁻ t : ℝ, ENNReal.ofReal (t ^ (p - 3)) *
      (if a ≤ t then ENNReal.ofReal (a ^ (2 : ℕ)) else 0) ∂halfLine) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal (a ^ p) := by
  by_cases ha0 : a = 0
  · simp [ha0, Real.zero_rpow (by linarith : p ≠ 0)]
  have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hExp : p - 3 < -1 := by linarith
  have hIndicator : (fun t : ℝ => ENNReal.ofReal (t ^ (p - 3)) *
      (if a ≤ t then ENNReal.ofReal (a ^ (2 : ℕ)) else 0)) =
      (Ici a).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (p - 3)) *
        ENNReal.ofReal (a ^ (2 : ℕ))) := by
    funext t
    by_cases ht : a ≤ t
    · rw [ite_eq_left ht, Set.indicator_of_mem (mem_Ici.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_notMem (fun hm => ht (mem_Ici.mp hm)), mul_zero]
  have hDomain : Ici a ⊆ Ioi (0 : ℝ) := fun _ ht => haPos.trans_le ht
  have hPowerInt : IntegrableOn (fun t : ℝ => t ^ (p - 3)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hExp haPos
  have hPowerNonneg :
      0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi a)] (fun t : ℝ => t ^ (p - 3)) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht =>
      Real.rpow_nonneg (haPos.trans ht).le _)
  have hAntiderivative : (∫ t : ℝ in Ioi a, t ^ (p - 3)) = a ^ (p - 2) / (2 - p) := by
    rw [integral_Ioi_rpow_of_lt hExp haPos, show p - 3 + 1 = p - 2 by ring,
      show 2 - p = -(p - 2) by ring, div_neg, neg_div]
  have hLin : (∫⁻ t : ℝ in Ioi a, ENNReal.ofReal (t ^ (p - 3))) =
      ENNReal.ofReal (a ^ (p - 2) / (2 - p)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hPowerInt hPowerNonneg, hAntiderivative]
  have hPower : a ^ (p - 2) * a ^ (2 : ℕ) = a ^ p := by
    calc
      _ = a ^ (p - 2) * a ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = a ^ ((p - 2) + 2) := (Real.rpow_add haPos _ _).symm
      _ = _ := by rw [show p - 2 + 2 = p by ring]
  have hCoef : 0 ≤ 1 / (2 - p) := div_nonneg zero_le_one (sub_nonneg.mpr hp2.le)
  rw [hIndicator, lintegral_indicator measurableSet_Ici]
  change (∫⁻ t : ℝ, ENNReal.ofReal (t ^ (p - 3)) * ENNReal.ofReal (a ^ (2 : ℕ))
    ∂halfLine.restrict (Ici a)) = _
  rw [show halfLine.restrict (Ici a) = (volume : Measure ℝ).restrict (Ioi a) by
    unfold halfLine
    rw [Measure.restrict_restrict_of_subset hDomain, ← restrict_Ioi_eq_restrict_Ici] ]
  calc
    _ = (∫⁻ t : ℝ in Ioi a, ENNReal.ofReal (t ^ (p - 3))) * ENNReal.ofReal (a ^ (2 : ℕ)) :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((a ^ (p - 2) / (2 - p)) * a ^ (2 : ℕ)) := by
      rw [hLin, ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha _) (by linarith))]
    _ = _ := by
      rw [show (a ^ (p - 2) / (2 - p)) * a ^ (2 : ℕ) =
        (1 / (2 - p)) * (a ^ (p - 2) * a ^ (2 : ℕ)) by ring, hPower, ENNReal.ofReal_mul hCoef]

run_cmd recordBoundary "LOW_TAIL_EXACT_HEIGHT_TO_INFINITY_POWER_END"

theorem original_newton_interpolation_power_tail_moments :
  let μ : Measure E4 := volume;
    ∀ p : ℝ, 1 < p → p < 2 →
    ∀ f : E4 → ℝ, Measurable f →
      let J := ∫⁻ x : E4, ENNReal.ofReal (|f x| ^ p) ∂μ;
      let H := fun t : ℝ => ∫⁻ x : E4, if t < |f x| then ENNReal.ofReal |f x| else 0 ∂μ;
      let L := fun t : ℝ => ∫⁻ x : E4, if |f x| ≤ t then ENNReal.ofReal (|f x| ^ 2) else 0 ∂μ;
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * H t) =
        ENNReal.ofReal (1 / (p - 1)) * J ∧
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 3)) * L t) =
        ENNReal.ofReal (1 / (2 - p)) * J := by
  intro μ p hp hp2 f hf J H L
  let F (t : ℝ) (x : E4) := if t < |f x| then ENNReal.ofReal |f x| else 0
  let G (t : ℝ) (x : E4) := if |f x| ≤ t then ENNReal.ofReal (|f x| ^ (2 : ℕ)) else 0
  have hAbs : Measurable (fun z : ℝ × E4 => |f z.2|) :=
    continuous_abs.measurable.comp (hf.comp measurable_snd)
  have hSquared : Measurable (fun z : ℝ × E4 => |f z.2| ^ (2 : ℕ)) :=
    (continuous_pow 2 : Continuous (fun a : ℝ => a ^ (2 : ℕ))).measurable.comp hAbs
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst hAbs)
      (ENNReal.measurable_ofReal.comp hAbs) measurable_const
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_le hAbs measurable_fst)
      (ENNReal.measurable_ofReal.comp hSquared) measurable_const
  constructor
  · calc
      _ = ∫⁻ x : E4, (∫⁻ t : ℝ, ENNReal.ofReal (t ^ (p - 2)) * F t x ∂halfLine) ∂μ :=
        tonelli_positive_weight (p - 2) F hF
      _ = ∫⁻ x : E4, ENNReal.ofReal (1 / (p - 1)) * ENNReal.ofReal (|f x| ^ p) ∂μ :=
        lintegral_congr (fun x => upper_tail_section p |f x| hp (abs_nonneg _))
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · calc
      _ = ∫⁻ x : E4, (∫⁻ t : ℝ, ENNReal.ofReal (t ^ (p - 3)) * G t x ∂halfLine) ∂μ :=
        tonelli_positive_weight (p - 3) G hG
      _ = ∫⁻ x : E4, ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal (|f x| ^ p) ∂μ :=
        lintegral_congr (fun x => lower_tail_section p |f x| hp hp2 (abs_nonneg _))
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

run_cmd recordBoundary "ORIGINAL_EXTENDED_POWER_TAIL_MOMENTS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePowerTailMoments

set_option linter.ambiguousOpen false
