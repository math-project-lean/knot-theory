import KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution
import KnotHolonomy.ProofExecution20261113.S4NativeGaussianInitialMass
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianParametrixInitialIdentity


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B668:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_32887a249c08_B668_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B668" then
    IO.FS.withFile "B668_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

local instance : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
local instance : BorelSpace S4 := S4RoundVolume.borelSpace
local instance : IsFiniteMeasure S4RoundVolume.roundVolume :=
  S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1

private abbrev μ := S4RoundVolume.roundVolume
private abbrev rightZero : Filter ℝ := 𝓝[Ioi (0 : ℝ)] 0

private def angular (p q : S4) : ℝ := InnerProductGeometry.angle (p : E5) (q : E5)

private def gauss (t : ℝ) (p q : S4) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(angular p q ^ 2) / (4 * t))

private theorem angular_continuous (p : S4) : Continuous (angular p) := by
  have hUnit (q : S4) : ‖(q : E5)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have hEq : angular p = fun q : S4 => Real.arccos (inner ℝ (p : E5) (q : E5)) := by
    funext q
    simp only [angular, InnerProductGeometry.angle, hUnit, mul_one, div_one]
  rw [hEq]
  exact Real.continuous_arccos.comp ((innerSL ℝ (p : E5)).continuous.comp continuous_subtype_val)

private theorem angular_self (p : S4) : angular p p = 0 := by
  have hp : ‖(p : E5)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hn : (p : E5) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  exact InnerProductGeometry.angle_self hn

private theorem gaussian_nonnegative (t : ℝ) (p q : S4) : 0 ≤ gauss t p q := by
  unfold gauss
  positivity

private theorem gaussian_continuous (t : ℝ) (p : S4) : Continuous (gauss t p) :=
  continuous_const.mul
    (Real.continuous_exp.comp (((angular_continuous p).pow 2).neg.div_const (4*t)))

private theorem normalized_mass_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (t : ℝ), 0 < t → ∀ p : S4,
      Integrable (gauss t p) μ ∧ (∫ q : S4, gauss t p q ∂μ) ≤ M := by
  obtain ⟨_, _, _, C, hC, hMass, _⟩ :=
    S4NativeRoundGaussianConvolution.original_round_volume_has_uniform_gaussian_mass_and_convolution
  refine ⟨C * (Real.pi⁻¹) ^ 2, by positivity, ?_⟩
  intro t ht p
  let b : ℝ := ((4 * Real.pi * t) ^ 2)⁻¹
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  obtain ⟨hi, hm⟩ := hMass (4*t) p (by positivity)
  refine ⟨hi.const_mul b, ?_⟩
  calc
    _ = b * ∫ q : S4, Real.exp (-(angular p q ^ 2) / (4*t)) ∂μ := integral_const_mul _ _
    _ ≤ b * (C * (4*t)^2) := mul_le_mul_of_nonneg_left hm hb
    _ = C * (Real.pi⁻¹)^2 := by
      dsimp only [b]
      field_simp [ht.ne', Real.pi_ne_zero]


private def cutRadius : ℝ := Real.pi / 4

private theorem cutRadius_pos : 0 < cutRadius := by
  unfold cutRadius
  positivity

private theorem cutRadius_lt_half_pi : cutRadius < Real.pi / 2 := by
  unfold cutRadius
  linarith [Real.pi_pos]

private theorem cutRadius_lt_pi : cutRadius < Real.pi := by
  unfold cutRadius
  linarith [Real.pi_pos]

private def halfRadius : ℝ := cutRadius / 2

private theorem halfRadius_pos : 0 < halfRadius := div_pos cutRadius_pos (by norm_num)

private def tailConstant : ℝ := 32 / halfRadius ^ 2

private theorem tailConstant_nonnegative : 0 ≤ tailConstant :=
  div_nonneg (by norm_num) (sq_nonneg _)

private theorem gaussian_far_pointwise {t : ℝ} (ht : 0 < t) {p q : S4}
    (hd : halfRadius ≤ angular p q) :
    gauss t p q ≤ (tailConstant * t) * gauss (2*t) p q := by
  let d := angular p q
  have hd2 : halfRadius^2 ≤ d^2 :=
    pow_le_pow_left₀ halfRadius_pos.le hd 2
  let a : ℝ := halfRadius^2 / (8*t)
  have ha : 0 < a := div_pos (pow_pos halfRadius_pos _) (by positivity)
  have he : a ≤ Real.exp a :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-a) ≤ a⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ ha he
  have hExp : Real.exp (-d^2/(8*t)) ≤ a⁻¹ :=
    (Real.exp_le_exp.mpr (by
      dsimp only [a]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_neg hd2) (by positivity))).trans hInv
  have hTailCoefficient : 4 * a⁻¹ = tailConstant * t := by
    unfold tailConstant
    dsimp only [a]
    field_simp [halfRadius_pos.ne', ht.ne']
    ring
  have hFactor : gauss t p q = 4 * Real.exp (-d^2/(8*t)) * gauss (2*t) p q := by
    have hScale : ((4 * Real.pi * t) ^ 2)⁻¹ =
        4 * ((4 * Real.pi * (2*t)) ^ 2)⁻¹ := by
      field_simp [ht.ne',Real.pi_ne_zero]
      norm_num
    have hExpSplit : Real.exp (-d^2/(4*t)) =
        Real.exp (-d^2/(8*t)) * Real.exp (-d^2/(4*(2*t))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ht.ne']
      ring
    change ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-d^2/(4*t)) =
      4 * Real.exp (-d^2/(8*t)) *
        (((4 * Real.pi * (2*t)) ^ 2)⁻¹ * Real.exp (-d^2/(4*(2*t))))
    rw [hScale,hExpSplit]
    ring
  rw [hFactor, ← hTailCoefficient]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num))
    (gaussian_nonnegative _ _ _)

run_cmd recordBoundary "ACTUAL_ROUND_MASS_AND_GAUSSIAN_TAIL"

private def cutoff (s : ℝ) : ℝ := max 0 (min 1 (2 - 2*(s/cutRadius)))

private theorem cutoff_continuous : Continuous cutoff :=
  continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul (continuous_id.div_const _))))

private theorem cutoff_bounds (s : ℝ) : 0 ≤ cutoff s ∧ cutoff s ≤ 1 := by
  change 0 ≤ max 0 (min 1 (2-2*(s/cutRadius))) ∧ max 0 (min 1 (2-2*(s/cutRadius))) ≤ 1
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem cutoff_eq_one {s : ℝ} (h : s ≤ halfRadius) : cutoff s = 1 := by
  have ht : s / cutRadius ≤ 1/2 := (div_le_iff₀ cutRadius_pos).2 (by
    dsimp only [halfRadius] at h
    linarith)
  unfold cutoff
  rw [min_eq_left (show (1:ℝ) ≤ 2-2*(s/cutRadius) by linarith), max_eq_right (by norm_num)]

private theorem cutoff_eq_zero {s : ℝ} (h : cutRadius ≤ s) : cutoff s = 0 := by
  have ht : 1 ≤ s / cutRadius := (le_div_iff₀ cutRadius_pos).2 (by simpa only [one_mul] using h)
  unfold cutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem gaussian_compensation_pos {s : ℝ} (hs : 0 ≤ s) (h1 : s < cutRadius) :
    0 < Real.sqrt (Real.sinc s ^ 3) := by
  have hsinc : 0 < Real.sinc s := by
    by_cases h0 : s = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero h0]
      have hpos := lt_of_le_of_ne hs (Ne.symm h0)
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos (h1.trans cutRadius_lt_pi)) hpos
  exact Real.sqrt_pos.2 (pow_pos hsinc _)

private theorem eventually_small_positive :
    ∀ᶠ t in rightZero, 0 < t ∧ t ≤ 1 := by
  have hNear : Iio (1 : ℝ) ∈ rightZero :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hNear] with t ht h1
  exact ⟨ht, h1.le⟩

private theorem error_limit {F : Type*} [NormedAddCommGroup F] {g : ℝ → F} {M : ℝ}
    (h : ∀ (t : ℝ), 0 < t → t ≤ 1 → ‖g t‖ ≤ M*t) :
    Tendsto g rightZero (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hId : Tendsto (fun t : ℝ => t) rightZero (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hScalar : Tendsto (fun t : ℝ => M*t) rightZero (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hId
  simp only [dist_zero_right]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hScalar
  filter_upwards [eventually_small_positive] with t ht using h t ht.1 ht.2

section ContinuousIntegrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem round_integrable {g : S4 → F} (h : Continuous g) : Integrable g μ :=
  h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

omit [CompleteSpace F] in
private theorem integral_norm_le_mass {g : S4 → F} {G : S4 → ℝ} {C M : ℝ}
    (hg : Integrable g μ) (hG : Integrable G μ) (hC : 0 ≤ C)
    (hMass : (∫ q : S4, G q ∂μ) ≤ M) (hNorm : ∀ q : S4, ‖g q‖ ≤ C * G q) :
    ‖∫ q : S4, g q ∂μ‖ ≤ C * M := by
  calc
    _ ≤ ∫ q : S4, ‖g q‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ q : S4, C * G q ∂μ := integral_mono hg.norm (hG.const_mul C) hNorm
    _ = C * ∫ q : S4, G q ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass hC

end ContinuousIntegrals

private theorem continuous_eval {X : Type*} [TopologicalSpace X] {m : ℕ}
    {K : X → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hK : ∀ v, Continuous (fun w => K w v))
    {f : X → EuclideanSpace ℂ (Fin m)} (hf : Continuous f) :
    Continuous (fun w => K w (f w)) := by
  let b := PiLp.basisFun 2 ℂ (Fin m)
  have hExp (w : X) : (∑ i, f w i • b i) = f w := by
    simpa only [b, PiLp.basisFun_repr] using b.sum_repr (f w)
  have hEq : (fun w => K w (f w)) = fun w => ∑ i, f w i • K w (b i) := by
    funext w
    calc
      _ = K w (∑ i, f w i • b i) := congrArg (fun v => K w v) (hExp w).symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hEq]
  exact continuous_finsetSum _ (fun i _ => ((PiLp.continuous_apply _ _ i).comp hf).smul (hK (b i)))

run_cmd recordBoundary "ACTUAL_CONTINUOUS_VARYING_COLUMNS"

section CutoffInitial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem cutoff_integral_initial (p : S4)
    (e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ) {v : S4 → F} (hv : Continuous v) :
    Tendsto (fun t : ℝ => ∫ q : S4, (gauss t p q * cutoff (angular p q)) • v q ∂μ)
      rightZero (𝓝 (v p)) := by
  classical
  let jac (q : S4) := Real.sqrt (Real.sinc (angular p q) ^ 3)
  let F₀ : S4 → F := fun q => jac q • v q
  have hjac : Continuous jac :=
    Real.continuous_sqrt.comp ((Real.continuous_sinc.comp (angular_continuous p)).pow 3)
  have hF : Continuous F₀ := hjac.smul hv
  let f₀ : ContinuousMap S4 F := ⟨F₀,hF⟩
  have hBound : ∃ M : ℝ, ∀ q : S4, angular p q < cutRadius → ‖F₀ q‖ ≤ M :=
    ⟨‖f₀‖, fun q _ => f₀.norm_coe_le_norm q⟩
  have hOriginal :=
    S4NativeGaussianInitialMass.original_cutoff_gaussian_radial_leading_term_has_initial_identity
      F p e cutRadius cutRadius_pos cutRadius_lt_half_pi cutoff cutoff_continuous
      (cutoff_eq_one halfRadius_pos.le) cutoff_bounds (fun _ h => cutoff_eq_zero h)
      F₀ hF.stronglyMeasurable hF.continuousAt hBound
  let W (t : ℝ) (q : S4) :=
    if angular p q < cutRadius then gauss t p q * (cutoff (angular p q) / jac q) else 0
  have hLim : Tendsto (fun t : ℝ => ∫ q : S4, W t q • F₀ q ∂μ)
      rightZero (𝓝 (F₀ p)) := hOriginal.2
  have hDiag : F₀ p = v p := by simp [F₀, jac, angular_self p]
  have hValue (t : ℝ) (q : S4) :
      W t q • F₀ q = (gauss t p q * cutoff (angular p q)) • v q := by
    by_cases hq : angular p q < cutRadius
    · have hJacPos : 0 < jac q :=
        gaussian_compensation_pos (InnerProductGeometry.angle_nonneg _ _) hq
      have hCoefficient :
          gauss t p q * (cutoff (angular p q) / jac q) * jac q =
            gauss t p q * cutoff (angular p q) := by
        rw [mul_assoc, div_mul_cancel₀ _ hJacPos.ne']
      simp only [W, ite_eq_left hq, F₀, smul_smul, hCoefficient]
    · have hCut := cutoff_eq_zero (not_lt.mp hq)
      simp only [W, ite_eq_right hq, hCut, zero_smul, mul_zero]
  have hEq :
      (fun t : ℝ => ∫ q : S4, W t q • F₀ q ∂μ) =
        (fun t : ℝ => ∫ q : S4, (gauss t p q * cutoff (angular p q)) • v q ∂μ) := by
    funext t
    exact integral_congr_ae (Eventually.of_forall (hValue t))
  rwa [← hEq, ← hDiag]

omit [CompleteSpace F] in
private theorem cutoff_tail (p : S4) (v : ContinuousMap S4 F)
    {M : ℝ}
    (hMass : ∀ (t : ℝ), 0 < t → ∀ x : S4,
      Integrable (gauss t x) μ ∧ (∫ q : S4, gauss t x q ∂μ) ≤ M)
    {t : ℝ} (ht : 0 < t) :
    ‖(∫ q : S4, gauss t p q • v q ∂μ) -
        (∫ q : S4, (gauss t p q * cutoff (angular p q)) • v q ∂μ)‖ ≤
      (tailConstant * ‖v‖ * M) * t := by
  let a : S4 → F := fun q => gauss t p q • v q
  let b : S4 → F := fun q => (gauss t p q * cutoff (angular p q)) • v q
  have ha : Continuous a := (gaussian_continuous t p).smul v.continuous
  have hb : Continuous b :=
    ((gaussian_continuous t p).mul (cutoff_continuous.comp (angular_continuous p))).smul v.continuous
  have hDiff (q : S4) : a q - b q = (gauss t p q * (1 - cutoff (angular p q))) • v q := by
    change (gauss t p q) • v q - (gauss t p q * cutoff (angular p q)) • v q = _
    rw [← sub_smul]
    congr 1
    ring
  have hNorm (q : S4) : ‖a q - b q‖ ≤ ((tailConstant*t)*‖v‖) * gauss (2*t) p q := by
    have hg : 0 ≤ gauss t p q := gaussian_nonnegative _ _ _
    have hComp : 0 ≤ 1-cutoff (angular p q) := sub_nonneg.mpr (cutoff_bounds _).2
    have hRest : 1-cutoff (angular p q) ≤ 1 := sub_le_self _ (cutoff_bounds _).1
    by_cases hNear : angular p q ≤ halfRadius
    · rw [hDiff, cutoff_eq_one hNear, sub_self, mul_zero, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg tailConstant_nonnegative ht.le) (norm_nonneg _))
        (gaussian_nonnegative _ _ _)
    · rw [hDiff, norm_smul, Real.norm_of_nonneg (mul_nonneg hg hComp)]
      calc
        _ ≤ gauss t p q * ‖v‖ :=
          calc
            _ ≤ (gauss t p q * 1) * ‖v q‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRest hg) (norm_nonneg _)
            _ ≤ _ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm q) hg
        _ ≤ ((tailConstant*t)*gauss (2*t) p q) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (gaussian_far_pointwise ht (le_of_lt (not_le.mp hNear)))
            (norm_nonneg _)
        _ = _ := by ring
  have hm := hMass (2*t) (by positivity) p
  have hIntegrated := integral_norm_le_mass (round_integrable (ha.sub hb)) hm.1
    (mul_nonneg (mul_nonneg tailConstant_nonnegative ht.le) (norm_nonneg v)) hm.2 hNorm
  change ‖∫ q : S4, a q - b q ∂μ‖ ≤ (tailConstant*t)*‖v‖*M at hIntegrated
  rw [integral_sub (round_integrable ha) (round_integrable hb)] at hIntegrated
  calc
    _ ≤ ((tailConstant*t)*‖v‖) * M := hIntegrated
    _ = _ := by ring

end CutoffInitial

run_cmd recordBoundary "ACTUAL_B637_CUTOFF_MASS_AND_CONTINUOUS_BOUNDARY_TAIL"

private theorem tendsto_ennreal_power_at_zero {a : ℝ} (ha : 0 < a)
    {g : ℝ → ℝ≥0∞} (hg : Tendsto g rightZero (𝓝 (0 : ℝ≥0∞))) :
    Tendsto (fun t : ℝ => g t ^ a) rightZero (𝓝 (0 : ℝ≥0∞)) := by
  let power : ℝ≥0∞ → ℝ≥0∞ := fun r => r ^ a
  have hZero : power 0 = 0 := ENNReal.zero_rpow_of_pos ha
  have hCont : Continuous power := ENNReal.continuous_rpow_const
  have hAt : Tendsto power (𝓝 (0 : ℝ≥0∞)) (𝓝 (power 0)) := hCont.tendsto 0
  rw [hZero] at hAt
  change Tendsto (power ∘ g) rightZero (𝓝 (0 : ℝ≥0∞))
  exact hAt.comp hg

private theorem strong_L2_initial
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ft : ℝ → ContinuousMap S4 F) (f : ContinuousMap S4 F)
    {B : ℝ} (hB : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ p : S4, ‖Ft t p‖ ≤ B * ‖f‖)
    (hPoint : ∀ p : S4, Tendsto (fun t : ℝ => Ft t p) rightZero (𝓝 (f p))) :
    Tendsto (fun t : ℝ => ContinuousMap.toLp 2 μ ℂ (Ft t))
      rightZero (𝓝 (ContinuousMap.toLp 2 μ ℂ f)) := by
  let ψ (t : ℝ) (p : S4) : ℝ≥0∞ := ‖Ft t p - f p‖ₑ ^ (2:ℝ)
  let M : ℝ := B * ‖f‖ + ‖f‖
  let bound : ℝ≥0∞ := (ENNReal.ofReal M) ^ (2:ℝ)
  have hMeas (t : ℝ) : Measurable (ψ t) :=
    (ENNReal.continuous_rpow_const (y := 2)).measurable.comp
      ((Ft t).continuous.sub f.continuous).enorm.measurable
  have hBound : ∀ᶠ t in rightZero, ∀ᵐ p ∂μ, ψ t p ≤ bound := by
    filter_upwards [eventually_small_positive] with t ht
    apply ae_of_all
    intro p
    have ht' : ‖Ft t p - f p‖ ≤ M :=
      (norm_sub_le _ _).trans (add_le_add (hB t ht.1 ht.2 p) (f.norm_coe_le_norm p))
    have hNorm : ‖Ft t p - f p‖ₑ ≤ ENNReal.ofReal M := by
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal ht'
    exact ENNReal.rpow_le_rpow hNorm (by norm_num)
  have hFin : (∫⁻ _ : S4, bound ∂μ) ≠ (∞ : ℝ≥0∞) :=
    (lintegral_const_lt_top (by dsimp [bound]; finiteness)).ne
  have hLimits : ∀ᵐ p ∂μ, Tendsto (fun t => ψ t p) rightZero (𝓝 (0 : ℝ≥0∞)) := by
    apply ae_of_all
    intro p
    have hn : Tendsto (fun t : ℝ => ‖Ft t p - f p‖) rightZero (𝓝 (0:ℝ)) := by
      simpa only [sub_self, norm_zero] using ((hPoint p).sub_const (f p)).norm
    have he : Tendsto (fun t : ℝ => ‖Ft t p - f p‖ₑ) rightZero (𝓝 (0:ℝ≥0∞)) := by
      simpa only [ofReal_norm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hn
    change Tendsto (fun t : ℝ => ‖Ft t p - f p‖ₑ ^ (2 : ℝ)) rightZero (𝓝 (0 : ℝ≥0∞))
    exact tendsto_ennreal_power_at_zero (by norm_num : (0 : ℝ) < 2) he
  have hL : Tendsto (fun t : ℝ => ∫⁻ p, ψ t p ∂μ) rightZero (𝓝 (0:ℝ≥0∞)) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (fun _ : S4 => bound)
        (Eventually.of_forall hMeas) hBound hFin hLimits
  let intoL2 : ContinuousMap S4 F →L[ℂ] Lp F 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hDist (t : ℝ) :
      edist (intoL2 (Ft t)) (intoL2 f) = (∫⁻ p, ψ t p ∂μ) ^ (1/2 : ℝ) := by
    have ht : ⇑(intoL2 (Ft t)) =ᵐ[μ] Ft t := ContinuousMap.coeFn_toLp μ (Ft t)
    have hf : ⇑(intoL2 f) =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
    have hAESub :
        (⇑(intoL2 (Ft t)) - ⇑(intoL2 f)) =ᵐ[μ] (fun p => Ft t p - f p) := ht.sub hf
    calc
      _ = eLpNorm (⇑(intoL2 (Ft t)) - ⇑(intoL2 f)) 2 μ := Lp.edist_def _ _
      _ = eLpNorm (fun p => Ft t p - f p) 2 μ := eLpNorm_congr_ae hAESub
      _ = _ := by
        have hMeasDiff : AEStronglyMeasurable (fun p : S4 => Ft t p - f p) μ :=
          ((Ft t).continuous.sub f.continuous).aestronglyMeasurable
        have hFormula := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (p := (2 : ℝ≥0∞))
          (by norm_num) (by norm_num) hMeasDiff
        simpa only [ENNReal.toReal_ofNat, ψ] using hFormula
  have hRoot : Tendsto (fun t : ℝ => (∫⁻ p, ψ t p ∂μ) ^ (1/2 : ℝ))
      rightZero (𝓝 (0 : ℝ≥0∞)) :=
    tendsto_ennreal_power_at_zero (by norm_num : (0 : ℝ) < 1/2) hL
  apply tendsto_iff_edist_tendsto_0.2
  change Tendsto (fun t => edist (intoL2 (Ft t)) (intoL2 f)) rightZero (𝓝 (0 : ℝ≥0∞))
  exact hRoot.congr (fun t => (hDist t).symm)

run_cmd recordBoundary "NATIVE_L2_DOMINATED_CONVERGENCE"

section Assemble

variable (n : ℕ)

private abbrev Fiber := EuclideanSpace ℂ (Fin (n+n))
private abbrev Op := Fiber n →L[ℂ] Fiber n

set_option linter.unusedTactic false in
private theorem parametrix_initial_forward
    (P : S4 → Op n) (K : ℝ → S4 × S4 → Op n) (U : S4 × S4 → Op n)
    (hExp : ∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p:E5))ᗮ))
    (hU : ∀ v : Fiber n, Continuous (fun w : S4 × S4 => U w v))
    (hDiag : ∀ p : S4, U (p,p) = P p)
    (hK : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ v : Fiber n,
      Continuous (fun w : S4 × S4 => K t w v))
    (C : ℝ) (hC : 0 ≤ C)
    (hApprox : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (p q : S4) (v : Fiber n),
      ‖K t (p,q) v‖ ≤ C * gauss t p q * ‖v‖ ∧
      ‖K t (p,q) v - gauss t p q • U (p,q) v‖ ≤ C*t*gauss t p q*‖v‖)
    (f : ContinuousMap S4 (Fiber n)) (hP : ∀ p : S4, P p (f p) = f p) :
    ∃ Ft : ℝ → ContinuousMap S4 (Fiber n),
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : S4,
        Integrable (fun q : S4 => K t (p,q) (f q)) μ ∧
        Ft t p = ∫ q : S4, K t (p,q) (f q) ∂μ) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : S4, ‖Ft t p‖ ≤ B * ‖f‖) ∧
      (∀ p : S4, Tendsto (fun t : ℝ => Ft t p) rightZero (𝓝 (f p))) ∧
      Tendsto (fun t : ℝ => ContinuousMap.toLp 2 μ ℂ (Ft t)) rightZero
        (𝓝 (ContinuousMap.toLp 2 μ ℂ f)) := by
  classical
  obtain ⟨M,hM,hMass⟩ := normalized_mass_bound
  let col (t : ℝ) (p q : S4) : Fiber n := K t (p,q) (f q)
  have hInput : Continuous (fun w : S4 × S4 => f w.2) := f.continuous.comp continuous_snd
  have hJoint (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) : Continuous (Function.uncurry (col t)) :=
    continuous_eval (hK t ht h1) hInput
  have hCol (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) (p : S4) : Continuous (col t p) :=
    (hJoint t ht h1).comp (continuous_const.prodMk continuous_id)
  have hOutput (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) :
      Continuous (fun p : S4 => ∫ q : S4, col t p q ∂μ) := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := μ) (hJoint t ht h1) (s := univ) isCompact_univ
  let Ft (t : ℝ) : ContinuousMap S4 (Fiber n) :=
    if h : 0 < t ∧ t ≤ 1 then ⟨fun p => ∫ q : S4, col t p q ∂μ, hOutput t h.1 h.2⟩ else 0
  have hValue (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) (p : S4) :
      Ft t p = ∫ q : S4, col t p q ∂μ := by
    dsimp only [Ft]
    rw [dite_eq_left ⟨ht,h1⟩]
    rfl
  have hB (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) (p : S4) : ‖Ft t p‖ ≤ (C*M) * ‖f‖ := by
    have hp := hMass t ht p
    have hNorm (q : S4) : ‖col t p q‖ ≤ (C*‖f‖) * gauss t p q := by
      calc
        _ ≤ (C * gauss t p q) * ‖f q‖ := (hApprox t ht h1 p q (f q)).1
        _ ≤ (C * gauss t p q) * ‖f‖ :=
          mul_le_mul_of_nonneg_left (f.norm_coe_le_norm q) (mul_nonneg hC (gaussian_nonnegative _ _ _))
        _ = _ := by ring
    rw [hValue t ht h1 p]
    calc
      _ ≤ (C*‖f‖)*M := integral_norm_le_mass (round_integrable (hCol t ht h1 p))
        hp.1 (by positivity) hp.2 hNorm
      _ = _ := by ring
  run_tac do liftM (recordBoundary "LITERAL_BOCHNER_OPERATOR_AND_UNIFORM_NORM")
  have hPoint (p : S4) : Tendsto (fun t : ℝ => Ft t p) rightZero (𝓝 (f p)) := by
    obtain ⟨e⟩ := hExp p
    let u : ContinuousMap S4 (Fiber n) :=
      ⟨fun q => U (p,q) (f q), (continuous_eval hU hInput).comp (continuous_const.prodMk continuous_id)⟩
    let I (t : ℝ) := ∫ q : S4, gauss t p q • u q ∂μ
    let J (t : ℝ) := ∫ q : S4, (gauss t p q * cutoff (angular p q)) • u q ∂μ
    have hUVal : u p = f p := by
      change U (p,p) (f p) = f p
      rw [hDiag p]
      exact hP p
    have hCutLimit : Tendsto J rightZero (𝓝 (f p)) := by
      rw [← hUVal]
      exact cutoff_integral_initial p e u.continuous
    have hTail : Tendsto (fun t : ℝ => I t - J t) rightZero (𝓝 0) :=
      error_limit (fun _ ht _ => cutoff_tail p u hMass ht)
    have hError : Tendsto (fun t : ℝ => Ft t p - I t) rightZero (𝓝 0) := by
      apply error_limit (M := C * ‖f‖ * M)
      intro t ht h1
      let b (q : S4) := gauss t p q • u q
      have hb : Continuous b := (gaussian_continuous t p).smul u.continuous
      have ha := hCol t ht h1 p
      have hNorm (q : S4) : ‖col t p q - b q‖ ≤ (C*t*‖f‖) * gauss t p q := by
        calc
          _ ≤ (C*t*gauss t p q) * ‖f q‖ := (hApprox t ht h1 p q (f q)).2
          _ ≤ (C*t*gauss t p q) * ‖f‖ :=
            mul_le_mul_of_nonneg_left (f.norm_coe_le_norm q)
              (mul_nonneg (mul_nonneg hC ht.le) (gaussian_nonnegative _ _ _))
          _ = _ := by ring
      have hM0 := hMass t ht p
      have hInt := integral_norm_le_mass (round_integrable (ha.sub hb)) hM0.1
        (show 0 ≤ C*t*‖f‖ by positivity) hM0.2 hNorm
      change ‖∫ q : S4, col t p q - b q ∂μ‖ ≤ C*t*‖f‖*M at hInt
      rw [integral_sub (round_integrable ha) (round_integrable hb)] at hInt
      rw [hValue t ht h1 p]
      calc
        _ ≤ (C*t*‖f‖)*M := hInt
        _ = _ := by ring
    have hSum : Tendsto (fun t : ℝ => ((Ft t p - I t) + (I t - J t)) + J t)
        rightZero (𝓝 (f p)) := by
      simpa only [zero_add] using (hError.add hTail).add hCutLimit
    convert hSum using 1
    funext t
    abel
  run_tac do liftM (recordBoundary "ACTUAL_POINTWISE_NATIVE_INITIAL_IDENTITY")
  exact ⟨Ft, (fun t ht h1 p => ⟨round_integrable (hCol t ht h1 p), hValue t ht h1 p⟩),
    ⟨C*M, mul_nonneg hC hM.le, hB⟩, hPoint, strong_L2_initial Ft f hB hPoint⟩

end Assemble

run_cmd recordBoundary "CONTINUOUS_NORMALIZED_PARAMETRIX_AND_STRONG_INITIAL_VALUE"

private def exactParametrixInitialClaim : Prop :=
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
    let d := fun (w : S4 × S4) => InnerProductGeometry.angle (w.2 : E5) (w.1 : E5)
    let gauss := fun (t : ℝ) (w : S4 × S4) =>
      ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(d w ^ 2) / (4 * t))
    ∀ (n : ℕ),
    let F := EuclideanSpace ℂ (Fin (n+n))
    let M := F →L[ℂ] F
    ∀ (P : S4 → M) (K : ℝ → S4 × S4 → M) (U : S4 × S4 → M),
      (∀ (p : S4), Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) →
      (∀ v : F, Continuous (fun w : S4 × S4 => U w v)) →
      (∀ p : S4, U (p,p) = P p) →
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ v : F,
        Continuous (fun w : S4 × S4 => K t w v)) →
      ∀ (C : ℝ), 0 ≤ C →
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : F),
        ‖K t w v‖ ≤ C * gauss t w * ‖v‖ ∧
        ‖K t w v - gauss t w • U w v‖ ≤ C * t * gauss t w * ‖v‖) →
      ∀ (f : ContinuousMap S4 F), (∀ p : S4, P p (f p) = f p) →
      ∃ Ft : ℝ → ContinuousMap S4 F,
        (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ p : S4,
          Integrable (fun q : S4 => K t (p,q) (f q)) μ ∧
          Ft t p = ∫ q : S4, K t (p,q) (f q) ∂μ) ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ p : S4,
          ‖Ft t p‖ ≤ B * ‖f‖) ∧
        (∀ p : S4, Tendsto (fun t : ℝ => Ft t p) (𝓝[Ioi 0] 0) (𝓝 (f p))) ∧
        Tendsto (fun t : ℝ => ContinuousMap.toLp 2 μ ℂ (Ft t))
          (𝓝[Ioi 0] 0) (𝓝 (ContinuousMap.toLp 2 μ ℂ f))

theorem original_finite_physical_gaussian_parametrix_converges_in_native_l2 :
    exactParametrixInitialClaim := by
  unfold exactParametrixInitialClaim
  dsimp only
  intro n P K U hExp hU hDiag hK C hC hApprox f hP
  have hForward (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) (p q : S4)
      (v : EuclideanSpace ℂ (Fin (n+n))) :
      ‖K t (p,q) v‖ ≤ C * gauss t p q * ‖v‖ ∧
      ‖K t (p,q) v - gauss t p q • U (p,q) v‖ ≤ C*t*gauss t p q*‖v‖ := by
    simpa only [gauss, angular, InnerProductGeometry.angle_comm (q:E5) (p:E5)] using
      (hApprox t ht h1 (p,q) v)
  exact parametrix_initial_forward n P K U hExp hU hDiag hK C hC hForward f hP

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianParametrixInitialIdentity
