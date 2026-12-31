import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution
import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeNormalCoordinateRoundMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.PeakFunction

noncomputable section
open MeasureTheory Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

private def b637Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B637:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_79d16dc1b06f_B637_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B637" then
    IO.FS.withFile "B637_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b637Boundary "BEGIN"




namespace KnotHolonomy.ProofExecution20261113.S4NativeGaussianInitialMass
universe u

private def radialVolume (x : E4) : ℝ := Real.sinc ‖x‖ ^ 3

private def gaussianProfile (x : E4) : ℝ := (Real.pi ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2)

private def timeGaussian (t : ℝ) (x : E4) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * t))

private def gaussianScale (t : ℝ) : ℝ := (2 * Real.sqrt t)⁻¹

private theorem euclid4_finrank : Module.finrank ℝ E4 = 4 := by simp [E4]

private theorem gaussianProfile_mass : (∫ x : E4, gaussianProfile x) = 1 := by
  have hRaw := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E4) (b := 1) zero_lt_one
  have hRpow : Real.pi ^ (2 : ℝ) = Real.pi ^ (2 : ℕ) := Real.rpow_natCast _ _
  have hRaw' : (∫ x : E4, Real.exp (-‖x‖ ^ 2)) = Real.pi ^ 2 := by
    simpa only [euclid4_finrank, Nat.cast_ofNat, neg_one_mul, div_one,
      show (4 : ℝ) / 2 = 2 by norm_num, hRpow] using hRaw
  change (∫ x : E4, (Real.pi ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2)) = 1
  rw [integral_const_mul, hRaw', inv_mul_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero)]

private theorem gaussianProfile_tail :
    Tendsto (fun x : E4 => ‖x‖ ^ Module.finrank ℝ E4 * gaussianProfile x)
      (Bornology.cobounded E4) (𝓝 0) := by
  have hNorm : Tendsto (fun x : E4 => ‖x‖ ^ 2) (Bornology.cobounded E4) atTop :=
    (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp tendsto_norm_cobounded_atTop
  have hGauss := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hNorm).const_mul
    ((Real.pi ^ 2)⁻¹)
  simp only [mul_zero] at hGauss
  refine hGauss.congr' (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, euclid4_finrank, gaussianProfile]
  ring

private theorem gaussianScale_atTop :
    Tendsto gaussianScale (𝓝[Set.Ioi 0] (0 : ℝ)) atTop := by
  have hCont : Continuous (fun t : ℝ => 2 * Real.sqrt t) :=
    continuous_const.mul Real.continuous_sqrt
  have hZero : Tendsto (fun t : ℝ => 2 * Real.sqrt t) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hRight : Tendsto (fun t : ℝ => 2 * Real.sqrt t) (𝓝[Set.Ioi 0] 0) (𝓝 (2 * Real.sqrt 0)) :=
      (hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero, mul_zero] using hRight
  have hPos : ∀ᶠ t in 𝓝[Set.Ioi 0] (0 : ℝ), 2 * Real.sqrt t ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 ht)
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hZero,hPos⟩)

private theorem gaussianScale_value (t : ℝ) (ht : 0 < t) (x : E4) :
    gaussianScale t ^ Module.finrank ℝ E4 * gaussianProfile (gaussianScale t • x) =
      timeGaussian t x := by
  have hPos : 0 < gaussianScale t := inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.2 ht))
  have hSq : gaussianScale t ^ 2 = (4 * t)⁻¹ := by
    rw [gaussianScale, inv_pow, mul_pow, Real.sq_sqrt ht.le]
    norm_num
  have hNorm : ‖gaussianScale t • x‖ ^ 2 = ‖x‖ ^ 2 / (4 * t) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hPos, mul_pow, hSq]
    ring
  have hCoeff : gaussianScale t ^ 4 * (Real.pi ^ 2)⁻¹ = ((4 * Real.pi * t) ^ 2)⁻¹ := by
    rw [show gaussianScale t ^ 4 = (gaussianScale t ^ 2) ^ 2 by ring, hSq]
    field_simp [Real.pi_ne_zero, ht.ne']
  rw [euclid4_finrank, gaussianProfile, timeGaussian, hNorm, ← mul_assoc, hCoeff]
  congr 2
  ring

private theorem radialSinc_pos {ρ : ℝ} (hρ : ρ < Real.pi) (x : E4) (hx : ‖x‖ < ρ) :
    0 < Real.sinc ‖x‖ := by
  by_cases hz : ‖x‖ = 0
  · simp [hz]
  rw [Real.sinc_of_ne_zero hz]
  have hn := lt_of_le_of_ne (norm_nonneg x) (fun he => hz he.symm)
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hn (hx.trans hρ)) hn

private theorem radialVolume_pos {ρ : ℝ} (hρ : ρ < Real.pi) (x : E4) (hx : ‖x‖ < ρ) :
    0 < radialVolume x := pow_pos (radialSinc_pos hρ x hx) 3

private theorem radialVolume_le_one {ρ : ℝ} (hρ : ρ < Real.pi) (x : E4) (hx : ‖x‖ < ρ) :
    radialVolume x ≤ 1 := by
  unfold radialVolume
  simpa only [one_pow] using pow_le_pow_left₀ (radialSinc_pos hρ x hx).le (Real.sinc_le_one _) 3

run_cmd b637Boundary "ACTUAL_NORMALIZED_FOUR_DIMENSIONAL_GAUSSIAN"

set_option linter.unusedTactic false in
private theorem initial_mass_of_radial_measure
    {X A : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (μ : Measure X) (p : X) (r : X → ℝ) (hr : Continuous r) (ρ : ℝ)
    (hρ : 0 < ρ) (hπ : ρ < Real.pi)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hχ0 : χ 0 = 1)
    (hχb : ∀ a, 0 ≤ χ a ∧ χ a ≤ 1)
    (F : X → A) (hF : StronglyMeasurable F) (hFp : ContinuousAt F p)
    (hFBound : ∃ M : ℝ, ∀ q, r q < ρ → ‖F q‖ ≤ M)
    (N : E4 → X) (hN : Continuous N) (hN0 : N 0 = p)
    (hRadius : ∀ x ∈ Metric.ball (0 : E4) ρ, r (N x) = ‖x‖)
    (hMap : Measure.map N (((volume : Measure E4).restrict (Metric.ball (0 : E4) ρ)).withDensity
        (fun x => ENNReal.ofReal (radialVolume x))) = μ.restrict {q | r q < ρ}) :
    let K := fun (t : ℝ) (q : X) =>
      if r q < ρ then
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(r q) ^ 2 / (4 * t)) *
          (χ (r q) / Real.sqrt (Real.sinc (r q) ^ 3))
      else 0
    (∀ t : ℝ, 0 < t → Integrable (fun q => K t q • F q) μ) ∧
      Tendsto (fun t : ℝ => ∫ q, K t q • F q ∂μ) (𝓝[Set.Ioi 0] 0) (𝓝 (F p)) := by
  classical
  intro K
  let B := Metric.ball (0 : E4) ρ
  let C := {q : X | r q < ρ}
  let j (x : E4) := ENNReal.ofReal (radialVolume x)
  let μB := (volume : Measure E4).restrict B
  let η := μB.withDensity j
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB0 : (0 : E4) ∈ B := Metric.mem_ball_self hρ
  have hC : MeasurableSet C := (isOpen_lt hr continuous_const).measurableSet
  have hBNorm (x : E4) (hx : x ∈ B) : ‖x‖ < ρ := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hx
  have hMap' : Measure.map N η = μ.restrict C := hMap
  have hJ : Continuous radialVolume := (Real.continuous_sinc.comp continuous_norm).pow 3
  have hJm : Measurable j := hJ.measurable.ennreal_ofReal
  have hJtop : ∀ᵐ x ∂μB, j x < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hFinite : (volume : Measure E4) B < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E4) ρ).measure_lt_top
  let g₀ (x : E4) : A := (χ ‖x‖ * Real.sqrt (radialVolume x)) • F (N x)
  let g : E4 → A := B.indicator g₀
  have hCoeff : Continuous (fun x : E4 => χ ‖x‖ * Real.sqrt (radialVolume x)) :=
    (hχ.comp continuous_norm).mul (Real.continuous_sqrt.comp hJ)
  have hG₀Meas : StronglyMeasurable g₀ :=
    hCoeff.measurable.stronglyMeasurable.smul (hF.comp_measurable hN.measurable)
  obtain ⟨M, hM⟩ := hFBound
  have hBound (x : E4) (hx : x ∈ B) : ‖g₀ x‖ ≤ M := by
    have hn := hBNorm x hx
    have hs : Real.sqrt (radialVolume x) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (radialVolume_le_one hπ x hn)
    have hcoef := (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hχb ‖x‖).2).trans hs
    have hcoef₀ := mul_nonneg (hχb ‖x‖).1 (Real.sqrt_nonneg (radialVolume x))
    have hFN : ‖F (N x)‖ ≤ M := hM (N x) ((hRadius x hx).trans_lt hn)
    change ‖(χ ‖x‖ * Real.sqrt (radialVolume x)) • F (N x)‖ ≤ M
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans hFN
  have hG₀Int : Integrable g₀ μB :=
    IntegrableOn.of_bound hFinite hG₀Meas.aestronglyMeasurable M <| by
      filter_upwards [ae_restrict_mem hB] with x hx
      exact hBound x hx
  have hGInt : Integrable g := (integrable_indicator_iff hB).2 hG₀Int
  have hG₀Cont : ContinuousAt g₀ 0 := by
    have hFp' : ContinuousAt F (N 0) := by rwa [hN0]
    exact hCoeff.continuousAt.smul (hFp'.comp hN.continuousAt)
  have hGCont : ContinuousAt g 0 := by
    apply hG₀Cont.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E4) hρ] with x hx
    exact Set.indicator_of_mem hx _
  have hG0 : g 0 = F p := by
    simp [g, hB0, g₀, radialVolume, hχ0, hN0]
  run_tac do liftM (b637Boundary "SAME_RADIAL_AMPLITUDE_INTEGRABLE_AND_CONTINUOUS_AT_CENTER")
  have hKMeas (t : ℝ) : Measurable (K t) := by
    change Measurable (C.indicator (fun q : X =>
      ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(r q) ^ 2 / (4 * t)) *
        (χ (r q) / Real.sqrt (Real.sinc (r q) ^ 3))))
    have hExp : Continuous (fun q => Real.exp (-(r q) ^ 2 / (4 * t))) :=
      Real.continuous_exp.comp ((hr.pow 2).neg.div_const _)
    have hSqrt : Continuous (fun q => Real.sqrt (Real.sinc (r q) ^ 3)) :=
      Real.continuous_sqrt.comp ((Real.continuous_sinc.comp hr).pow 3)
    exact ((measurable_const.mul hExp.measurable).mul
      ((hχ.comp hr).measurable.div hSqrt.measurable)).indicator hC
  have hCind (t : ℝ) : C.indicator (fun q => K t q • F q) = fun q => K t q • F q := by
    funext q
    by_cases hq : q ∈ C
    · exact Set.indicator_of_mem hq _
    · rw [Set.indicator_of_notMem hq]
      have hqr : ¬ r q < ρ := hq
      change 0 = K t q • F q
      simp [K, hqr]
  have hPull (t : ℝ) (x : E4) (hx : x ∈ B) :
      (j x).toReal • (K t (N x) • F (N x)) = timeGaussian t x • g₀ x := by
    have hn := hBNorm x hx
    have hPos := radialVolume_pos hπ x hn
    have hSqrt : 0 < Real.sqrt (radialVolume x) := Real.sqrt_pos.2 hPos
    have hCap : r (N x) < ρ := (hRadius x hx).trans_lt hn
    have hForm : K t (N x) = timeGaussian t x * (χ ‖x‖ / Real.sqrt (radialVolume x)) := by
      simp only [K, ite_eq_left hCap, hRadius x hx, timeGaussian, radialVolume]
    have hRatio : radialVolume x / Real.sqrt (radialVolume x) = Real.sqrt (radialVolume x) :=
      (div_eq_iff hSqrt.ne').2 (Real.mul_self_sqrt hPos.le).symm
    rw [show (j x).toReal = radialVolume x from ENNReal.toReal_ofReal hPos.le, hForm, smul_smul]
    change (radialVolume x * (timeGaussian t x * (χ ‖x‖ / Real.sqrt (radialVolume x)))) • F (N x) =
      timeGaussian t x • ((χ ‖x‖ * Real.sqrt (radialVolume x)) • F (N x))
    rw [smul_smul]
    have hScalar :
        radialVolume x * (timeGaussian t x * (χ ‖x‖ / Real.sqrt (radialVolume x))) =
          timeGaussian t x * (χ ‖x‖ * Real.sqrt (radialVolume x)) := by
      calc
        _ = timeGaussian t x * (χ ‖x‖ * (radialVolume x / Real.sqrt (radialVolume x))) := by ring
        _ = _ := by rw [hRatio]
    rw [hScalar]
  have hPullAE (t : ℝ) : (fun x => (j x).toReal • (K t (N x) • F (N x))) =ᵐ[μB]
      fun x => timeGaussian t x • g₀ x := by
    filter_upwards [ae_restrict_mem hB] with x hx
    exact hPull t x hx
  have hTransfer (t : ℝ) (ht : 0 < t) :
      Integrable (fun q => K t q • F q) μ ∧
      (∫ q, K t q • F q ∂μ) = ∫ x, timeGaussian t x • g x := by
    have hGaussCont : Continuous (timeGaussian t) :=
      continuous_const.mul (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _))
    have hGaussBound (x : E4) : ‖timeGaussian t x‖ ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by
      have hExp : Real.exp (-‖x‖ ^ 2 / (4*t)) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold timeGaussian; positivity)]
      exact mul_le_of_le_one_right (by positivity) hExp
    have hFlatInt : Integrable (fun x => timeGaussian t x • g₀ x) μB :=
      hG₀Int.bdd_smul _ hGaussCont.aestronglyMeasurable
        (Filter.Eventually.of_forall hGaussBound)
    have hWeightedInt : Integrable (fun x => K t (N x) • F (N x)) η :=
      (integrable_withDensity_iff_integrable_smul₀' hJm.aemeasurable hJtop).2
        (hFlatInt.congr (hPullAE t).symm)
    have hStrong : StronglyMeasurable (fun q => K t q • F q) :=
      (hKMeas t).stronglyMeasurable.smul hF
    have hCapInt : Integrable (fun q => K t q • F q) (μ.restrict C) := by
      rw [← hMap']
      exact (integrable_map_measure hStrong.aestronglyMeasurable hN.measurable.aemeasurable).2 hWeightedInt
    constructor
    · rw [← hCind t]
      exact (integrable_indicator_iff hC).2 hCapInt
    · calc
        _ = ∫ q, K t q • F q ∂μ.restrict C := by rw [← integral_indicator hC, hCind t]
        _ = ∫ x, K t (N x) • F (N x) ∂η := by
          rw [← hMap']
          exact integral_map hN.measurable.aemeasurable hStrong.aestronglyMeasurable
        _ = ∫ x, (j x).toReal • (K t (N x) • F (N x)) ∂μB :=
          integral_withDensity_eq_integral_toReal_smul hJm hJtop _
        _ = ∫ x, timeGaussian t x • g₀ x ∂μB := integral_congr_ae (hPullAE t)
        _ = ∫ x, timeGaussian t x • g x := by
          change (∫ x in B, timeGaussian t x • g₀ x) = _
          rw [← integral_indicator hB]
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun x => ?_
          by_cases hx : x ∈ B
          · simp [g, hx]
          · simp [g, hx]
  run_tac do liftM (b637Boundary "ORIGINAL_CAP_AND_B636_RESTRICTED_BOCHNER_TRANSFER")
  have hPeak := tendsto_integral_comp_smul_smul_of_integrable
    (μ := (volume : Measure E4)) (φ := gaussianProfile)
    (fun x => by unfold gaussianProfile; positivity) gaussianProfile_mass gaussianProfile_tail hGInt hGCont
  have hLimit := hPeak.comp gaussianScale_atTop
  rw [hG0] at hLimit
  refine ⟨fun t ht => (hTransfer t ht).1, hLimit.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (∫ x, (gaussianScale t ^ Module.finrank ℝ E4 * gaussianProfile (gaussianScale t • x)) • g x) =
    ∫ q, K t q • F q ∂μ
  rw [(hTransfer t ht).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg (fun a : ℝ => a • g x) (gaussianScale_value t ht x)

run_cmd b637Boundary "EXACT_GENERIC_RADIAL_TRANSPORT_AND_INITIAL_MASS"

set_option maxHeartbeats 400000 in
set_option linter.unusedTactic false in
theorem original_cutoff_gaussian_radial_leading_term_has_initial_identity :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    let d := fun (p q : S4) => InnerProductGeometry.angle (p : E5) (q : E5)
    ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A],
    ∀ p : S4,
    let V := (ℝ ∙ (p : E5))ᗮ
    ∀ (_e : E4 ≃ₗᵢ[ℝ] V) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
    ∀ (χ : ℝ → ℝ), Continuous χ → χ 0 = 1 →
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) → (∀ r, ρ ≤ r → χ r = 0) →
    ∀ (F : S4 → A), StronglyMeasurable F → ContinuousAt F p →
      (∃ M : ℝ, ∀ q : S4, d p q < ρ → ‖F q‖ ≤ M) →
    let K := fun (t : ℝ) (q : S4) =>
      if d p q < ρ then
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(d p q) ^ 2 / (4 * t)) *
          (χ (d p q) / Real.sqrt (Real.sinc (d p q) ^ 3))
      else 0
    (∀ t : ℝ, 0 < t → Integrable (fun q => K t q • F q) μ) ∧
    Tendsto (fun t : ℝ => ∫ q, K t q • F q ∂μ) (𝓝[Set.Ioi 0] 0) (𝓝 (F p)) := by
  intro μ d A iA iSpace iComplete p V e ρ hρ hHalf χ hχ hχ0 hχb _hCut F hF hFp hM K
  run_tac do liftM (b637Boundary "PUBLIC_BINDERS")
  have hπ : ρ < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  obtain ⟨N, hNValue, _, hN0, _, _, _, hRadius, hMap, _⟩ :=
    S4NativeNormalCoordinateRoundMeasure.original_normal_exponential_transports_literal_round_measure_with_radial_jacobian
      p e ρ hρ hHalf
  run_tac do liftM (b637Boundary "ACTUAL_B636_MEASURE")
  have hDist : Continuous (d p) := by
    change Continuous (fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5))
    have hn (q : S4) : ‖(q : E5)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using q.property
    have hAngle : (fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5)) =
        (fun q : S4 => Real.arccos (inner ℝ (p : E5) (q : E5))) := by
      funext q
      simp only [InnerProductGeometry.angle, hn, mul_one, div_one]
    rw [hAngle]
    exact Real.continuous_arccos.comp ((innerSL ℝ (p : E5)).continuous.comp continuous_subtype_val)
  run_tac do liftM (b637Boundary "ORIGINAL_ROUND_ANGLE_CONTINUOUS")
  have he : Continuous (fun x : E4 => ((e x : V) : E5)) :=
    continuous_subtype_val.comp e.continuous
  have hc : Continuous (fun x : E4 => Real.cos ‖x‖ • (p : E5)) :=
    (Real.continuous_cos.comp continuous_norm).smul continuous_const
  have hs : Continuous (fun x : E4 => Real.sinc ‖x‖ • ((e x : V) : E5)) :=
    (Real.continuous_sinc.comp continuous_norm).smul he
  have hNAmb : Continuous (fun x : E4 => (N x : E5)) :=
    (funext hNValue).symm ▸ hc.add hs
  have hN : Continuous N := hNAmb.subtype_mk (fun x => (N x).property)
  run_tac do liftM (b637Boundary "ACTUAL_B636_B212_ROUND_CHART_AND_B635_EXPONENTIAL")
  dsimp only [K]
  exact @initial_mass_of_radial_measure S4 A _ S4RoundVolume.borelMeasurableSpace
    S4RoundVolume.borelSpace iA iSpace iComplete μ p (d p) hDist ρ hρ hπ χ hχ hχ0 hχb
    F hF hFp hM N hN hN0 hRadius hMap

run_cmd b637Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeGaussianInitialMass
