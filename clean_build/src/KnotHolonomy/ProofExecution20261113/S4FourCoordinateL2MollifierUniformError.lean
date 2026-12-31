import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff _root_.Topology MeasureTheory ENNReal NNReal Interval

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierUniformError

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ : Measure E4 := volume
private abbrev H := Lp Coordinates 2 μ
private abbrev timeMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B385:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem time_mass : timeMeasure Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private theorem time_integral_const (r : ℝ) : (∫ _ : ℝ, r ∂timeMeasure) = r := by
  rw [integral_const]
  simp [Measure.real]

private theorem sq_time_integral_le (a : ℝ → ℝ) (ha : Continuous a) :
    (∫ t : ℝ, a t ∂timeMeasure) ^ 2 ≤ ∫ t : ℝ, a t ^ 2 ∂timeMeasure := by
  let m := ∫ t : ℝ, a t ∂timeMeasure
  have hSquare : Integrable (fun t : ℝ => a t ^ 2) timeMeasure := (ha.pow 2).integrableOn_Icc
  have hLinear : Integrable (fun t : ℝ => (2 * m) * a t) timeMeasure :=
    (ha.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).const_mul (2 * m)
  have hConst : Integrable (fun _ : ℝ => m ^ 2) timeMeasure := integrable_const _
  have hVari := integral_nonneg (μ := timeMeasure) (f := fun t : ℝ => (a t - m) ^ 2)
    (fun t => sq_nonneg (a t - m))
  have hExpand : (fun t : ℝ => (a t - m) ^ 2) =
      fun t : ℝ => (a t ^ 2 - (2 * m) * a t) + m ^ 2 := by
    funext t
    ring
  rw [hExpand] at hVari
  change 0 ≤ ∫ t : ℝ, ((fun v => a v ^ 2) - (fun v => (2 * m) * a v)) t +
    (fun _ : ℝ => m ^ 2) t ∂timeMeasure at hVari
  rw [integral_add (hSquare.sub hLinear) hConst] at hVari
  change 0 ≤ (∫ t : ℝ, a t ^ 2 - (2 * m) * a t ∂timeMeasure) +
    (∫ _ : ℝ, m ^ 2 ∂timeMeasure) at hVari
  rw [integral_sub hSquare hLinear, integral_const_mul, time_integral_const] at hVari
  change 0 ≤ (∫ t : ℝ, a t ^ 2 ∂timeMeasure) - (2 * m) * m + m ^ 2 at hVari
  change m ^ 2 ≤ _
  nlinarith

private theorem derivative_energy_integrable (u : E4 → Coordinates)
    (hDeriv : Continuous (fderiv ℝ u)) (hu : HasCompactSupport u) :
    Integrable (fun x : E4 => ‖fderiv ℝ u x‖ ^ 2) μ := by
  apply (hDeriv.norm.pow 2).integrable_of_hasCompactSupport
  have hSupport : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  apply hSupport.mono
  intro x hx
  by_contra h
  have hxZero : fderiv ℝ u x = 0 := by simpa only [Function.mem_support, not_not] using h
  exact hx (by simp [hxZero])

private theorem shift_pointwise (u : E4 → Coordinates) (hu : ContDiff ℝ ∞ u)
    (hDeriv : Continuous (fderiv ℝ u)) (x z : E4) :
    ‖u (x - z) - u x‖ ^ 2 ≤
      ‖z‖ ^ 2 * ∫ t : ℝ, ‖fderiv ℝ u (x - t • z)‖ ^ 2 ∂timeMeasure := by
  let path (t : ℝ) := x - t • z
  let B (t : ℝ) := -(fderiv ℝ u (path t) z)
  let d (t : ℝ) := ‖fderiv ℝ u (path t)‖
  have hPath : Continuous path := continuous_const.sub (continuous_id.smul continuous_const)
  have hB : Continuous B := ((hDeriv.comp hPath).clm_apply continuous_const).neg
  have hd : Continuous d := (hDeriv.comp hPath).norm
  have hFTC : (∫ t : ℝ, B t ∂timeMeasure) = u (x - z) - u x := by
    have hAt (t : ℝ) : HasDerivAt (u ∘ path) (B t) t := by
      have hPathAt : HasDerivAt path (-z) t := by
        simpa only [path, one_smul] using
          (((hasDerivAt_id' t).smul_const z).const_sub x)
      have hUAt : HasFDerivAt u (fderiv ℝ u (path t)) (path t) :=
        (hu.differentiable (by simp) (path t)).hasFDerivAt
      simpa only [B, map_neg] using (hUAt.comp_hasDerivAt t hPathAt)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun t _ => hAt t) (hB.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] at h
    simpa only [timeMeasure, path, Function.comp_apply, zero_smul, sub_zero, one_smul] using h
  have hBound (t : ℝ) : ‖B t‖ ≤ ‖z‖ * d t := by
    change ‖-(fderiv ℝ u (path t) z)‖ ≤ _
    rw [norm_neg, mul_comm]
    exact (fderiv ℝ u (path t)).le_opNorm z
  have hNorm : ‖u (x - z) - u x‖ ≤ ‖z‖ * ∫ t : ℝ, d t ∂timeMeasure := by
    rw [← hFTC, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hB.norm.integrableOn_Icc
        (continuous_const.mul hd).integrableOn_Icc hBound)
  have hdIntNonneg : 0 ≤ ∫ t : ℝ, d t ∂timeMeasure :=
    integral_nonneg (fun t => norm_nonneg _)
  calc
    ‖u (x - z) - u x‖ ^ 2 ≤ (‖z‖ * ∫ t : ℝ, d t ∂timeMeasure) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hdIntNonneg)).2 hNorm
    _ = ‖z‖ ^ 2 * (∫ t : ℝ, d t ∂timeMeasure) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_time_integral_le d hd) (sq_nonneg _)

run_cmd recordBoundary "PATH_FTC_AND_POINTWISE_SQUARED_ESTIMATE_END"

private theorem lp_sq_eq_toReal_lintegral (f : H) :
    ‖f‖ ^ 2 = (∫⁻ x : E4, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ).toReal := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) (Lp.aestronglyMeasurable f)
  have hPower : eLpNorm f (2 : ℝ≥0∞) μ ^ (2 : ℕ) =
      ∫⁻ x : E4, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
    have hENN : ((2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) := by norm_num
    have hReal : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [hENN, hReal, ENNReal.rpow_natCast] using h
  rw [Lp.norm_def, ← ENNReal.toReal_pow, hPower]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]

private theorem shift_l2_le (u : E4 → Coordinates) (hu : MemLp u 2 μ)
    (hSmooth : ContDiff ℝ ∞ u) (hDeriv : Continuous (fderiv ℝ u))
    (hEnergy : Integrable (fun x : E4 => ‖fderiv ℝ u x‖ ^ 2) μ)
    (T : E4 → H →ₗᵢ[ℝ] H)
    (hT : ∀ (z : E4) (v : H), (fun x : E4 => (T z v) x) =ᵐ[μ] fun x : E4 => v (x - z))
    (z : E4) :
    ‖T z (hu.toLp u) - hu.toLp u‖ ≤ ‖z‖ * Real.sqrt (∫ x : E4, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
  let U : H := hu.toLp u
  let d (x : E4) := ‖fderiv ℝ u x‖ ^ 2
  let e (x : E4) := ENNReal.ofReal (d x)
  let E := ∫ x : E4, d x ∂μ
  have hE : 0 ≤ E := integral_nonneg (fun x => sq_nonneg _)
  have hEL : ENNReal.ofReal E = ∫⁻ x : E4, e x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hEnergy (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have eMeas : Measurable e := (hDeriv.norm.pow 2).measurable.ennreal_ofReal
  have hSwap :
      (∫⁻ x : E4, ∫⁻ t : ℝ, e (x - t • z) ∂timeMeasure ∂μ) = ∫⁻ x : E4, e x ∂μ := by
    have hJoint : Measurable (fun v : E4 × ℝ => e (v.1 - v.2 • z)) :=
      eMeas.comp (continuous_fst.sub (continuous_snd.smul continuous_const)).measurable
    rw [lintegral_lintegral_swap hJoint.aemeasurable]
    have hInvariance (t : ℝ) : (∫⁻ x : E4, e (x - t • z) ∂μ) = ∫⁻ x : E4, e x ∂μ := by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right μ (-(t • z))).lintegral_comp eMeas
    simp only [hInvariance, lintegral_const, time_mass, mul_one]
  have hRow (x : E4) :
      ENNReal.ofReal (∫ t : ℝ, d (x - t • z) ∂timeMeasure) =
        ∫⁻ t : ℝ, e (x - t • z) ∂timeMeasure := by
    have hCont : Continuous (fun t : ℝ => d (x - t • z)) :=
      (hDeriv.norm.pow 2).comp (continuous_const.sub (continuous_id.smul continuous_const))
    exact ofReal_integral_eq_lintegral_ofReal hCont.integrableOn_Icc
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
  have hBound :
      (∫⁻ x : E4, ENNReal.ofReal (‖u (x - z) - u x‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (‖z‖ ^ 2 * E) := by
    calc
      _ ≤ ∫⁻ x : E4, ENNReal.ofReal (‖z‖ ^ 2) *
          (∫⁻ t : ℝ, e (x - t • z) ∂timeMeasure) ∂μ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (‖u (x - z) - u x‖ ^ 2) ≤ ENNReal.ofReal (‖z‖ ^ 2) *
          (∫⁻ t : ℝ, e (x - t • z) ∂timeMeasure)
        rw [← hRow, ← ENNReal.ofReal_mul (sq_nonneg ‖z‖)]
        exact ENNReal.ofReal_le_ofReal (shift_pointwise u hSmooth hDeriv x z)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hSwap, ← hEL,
          ENNReal.ofReal_mul (sq_nonneg ‖z‖)]
  have hShiftRep : (fun x : E4 => U (x - z)) =ᵐ[μ] fun x : E4 => u (x - z) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right μ (-z)).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
  have hRep : (fun x : E4 => (T z U - U) x) =ᵐ[μ] fun x : E4 => u (x - z) - u x := by
    filter_upwards [Lp.coeFn_sub (T z U) U, hT z U, hShiftRep, hu.coeFn_toLp]
      with x hx htx hz hux
    change (T z U - U) x = (T z U) x - U x at hx
    rw [hx, htx, hz, hux]
  have hSq : ‖T z U - U‖ ^ 2 ≤ ‖z‖ ^ 2 * E := by
    rw [lp_sq_eq_toReal_lintegral]
    have hIntegral : (∫⁻ x : E4, ENNReal.ofReal (‖(T z U - U) x‖ ^ 2) ∂μ) =
        ∫⁻ x : E4, ENNReal.ofReal (‖u (x - z) - u x‖ ^ 2) ∂μ :=
      lintegral_congr_ae (hRep.fun_comp fun y => ENNReal.ofReal (‖y‖ ^ 2))
    rw [hIntegral, ← ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg ‖z‖) hE)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg E))).1 ?_
  rw [mul_pow, Real.sq_sqrt hE]
  exact hSq

run_cmd recordBoundary "HAAR_TRANSLATION_AND_L2_ERROR_END"

private theorem average_error_le (k : E4 → ℝ) (T : E4 → H →ₗᵢ[ℝ] H)
    (hk : Integrable k μ) (hSupp : tsupport k = Metric.closedBall (0 : E4) 1)
    (hPos : ∀ z : E4, 0 ≤ k z) (hMass : ∫ z : E4, k z ∂μ = 1)
    (hInt : ∀ (v : H) (ε : ℝ), Integrable (fun z : E4 => k z • T (ε • z) v) μ)
    (U : H) (D : ℝ) (hD : 0 ≤ D)
    (hShift : ∀ z : E4, ‖T z U - U‖ ≤ ‖z‖ * D) (ε : ℝ) :
    ‖(∫ z : E4, k z • T (ε • z) U ∂μ) - U‖ ≤ |ε| * D := by
  let F (z : E4) := k z • (T (ε • z) U - U)
  have hKConst : Integrable (fun z : E4 => k z • U) μ := hk.smul_const U
  have hF : Integrable F μ := by
    have hEq : F = (fun z : E4 => k z • T (ε • z) U) - (fun z : E4 => k z • U) := by
      funext z
      exact smul_sub (k z) _ _
    rw [hEq]
    exact (hInt U ε).sub hKConst
  have hDiff : (∫ z : E4, F z ∂μ) = (∫ z : E4, k z • T (ε • z) U ∂μ) - U := by
    simp only [F, smul_sub]
    rw [integral_sub (hInt U ε) hKConst, integral_smul_const, hMass, one_smul]
  have hPointwise (z : E4) : ‖F z‖ ≤ k z * (|ε| * D) := by
    by_cases hz : ‖z‖ ≤ 1
    · have hSmall : ‖ε • z‖ ≤ |ε| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg ε) hz
      have hLocal := (hShift (ε • z)).trans (mul_le_mul_of_nonneg_right hSmall hD)
      change ‖k z • (T (ε • z) U - U)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hPos z)]
      exact mul_le_mul_of_nonneg_left hLocal (hPos z)
    · have hzOut : z ∉ tsupport k := by simpa [hSupp, Metric.mem_closedBall, dist_zero_right] using hz
      have hkZero : k z = 0 := by
        by_contra hne
        exact hzOut (subset_closure (show z ∈ Function.support k from hne))
      simp [F, hkZero]
  rw [← hDiff]
  calc
    _ ≤ ∫ z : E4, ‖F z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E4, k z * (|ε| * D) ∂μ := integral_mono hF.norm (hk.mul_const _) hPointwise
    _ = _ := by rw [integral_mul_const, hMass, one_mul]

run_cmd recordBoundary "ACTUAL_BOCHNER_AVERAGE_BOUND_END"

theorem actual_four_coordinate_mollification_uniform_l2_error :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
let H := Lp C 2 (volume : Measure E4);
∃ (k : E4 → ℝ) (T : E4 → H →ₗᵢ[ℝ] H),
  ContDiff ℝ ∞ k ∧
  tsupport k = Metric.closedBall (0 : E4) 1 ∧
  HasCompactSupport k ∧
  (∀ z : E4, 0 ≤ k z ∧ k (-z) = k z) ∧
  (∫ z : E4, k z ∂(volume : Measure E4)) = 1 ∧
  (∀ (z : E4) (u : H), (fun x : E4 => (T z u) x) =ᵐ[(volume : Measure E4)]
    fun x : E4 => u (x - z)) ∧
  (∀ u : H, Continuous (fun z : E4 => T z u)) ∧
  (∀ (u : H) (ε : ℝ), Integrable (fun z : E4 => k z • T (ε • z) u)
    (volume : Measure E4)) ∧
  (∀ (u : H) (ε : ℝ), ‖∫ z : E4, k z • T (ε • z) u ∂(volume : Measure E4)‖ ≤ ‖u‖) ∧
  (∀ u : H, Tendsto (fun ε : ℝ =>
    ∫ z : E4, k z • T (ε • z) u ∂(volume : Measure E4))
    (𝓝 (0 : ℝ)) (𝓝 u)) ∧
  ∀ (u : E4 → C) (hu : MemLp u 2 (volume : Measure E4)),
    ContDiff ℝ ∞ u → HasCompactSupport u →
    let d := fun x : E4 => ‖fderiv ℝ u x‖;
    let D₂ := Real.sqrt (∫ x : E4, d x ^ 2 ∂(volume : Measure E4));
    Integrable (fun x : E4 => d x ^ 2) (volume : Measure E4) ∧
    (∀ z : E4, ‖T z (hu.toLp u) - hu.toLp u‖ ≤ ‖z‖ * D₂) ∧
    (∀ ε : ℝ, ‖(∫ z : E4, k z • T (ε • z) (hu.toLp u) ∂(volume : Measure E4)) -
      hu.toLp u‖ ≤ |ε| * D₂) := by
  intro C H
  obtain ⟨k, T, hSmoothK, hSupport, hCompact, hPositiveEven, hMass, hTranslate,
    hContinuous, hIntegral, hContract, hConverges⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  refine ⟨k, T, hSmoothK, hSupport, hCompact, hPositiveEven, hMass, hTranslate,
    hContinuous, hIntegral, hContract, hConverges, ?_⟩
  intro u hu hSmooth hComp d D₂
  have hDeriv : Continuous (fderiv ℝ u) := hSmooth.continuous_fderiv (by simp)
  have hEnergy := derivative_energy_integrable u hDeriv hComp
  have hShift : ∀ z : E4, ‖T z (hu.toLp u) - hu.toLp u‖ ≤ ‖z‖ * D₂ :=
    shift_l2_le u hu hSmooth hDeriv hEnergy T hTranslate
  exact ⟨hEnergy, hShift,
    average_error_le k T (hSmoothK.continuous.integrable_of_hasCompactSupport hCompact)
      hSupport (fun z => (hPositiveEven z).1) hMass hIntegral (hu.toLp u) D₂
      (Real.sqrt_nonneg _) hShift⟩

run_cmd recordBoundary "EXACT_ORIGINAL_UNIFORM_MOLLIFIER_ERROR_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierUniformError
