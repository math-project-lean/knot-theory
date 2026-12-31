import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Filter Set
open scoped ContDiff MeasureTheory Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientOffSupport

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B310:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_62e056feca74_B310_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B310" then
    IO.FS.withFile "B310_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Φ (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private abbrev Φε (ε : ℝ) (x : E4) : ℝ :=
  -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2 + ε ^ 2)⁻¹

private abbrev D (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private abbrev U (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, Φ y * f (x - y)

private abbrev G (i : Fin 4) (x : E4) : ℝ :=
  x i / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2)

private abbrev Gε (ε : ℝ) (i : Fin 4) (x : E4) : ℝ :=
  x i / (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 2)

private abbrev reflected (f : E4 → ℝ) (x y : E4) : ℝ := f (x - y)

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (D f i) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

private theorem directional_compact {f : E4 → ℝ} (hf : HasCompactSupport f) (i : Fin 4) :
    HasCompactSupport (D f i) :=
  HasCompactSupport.fderiv_apply ℝ hf (basis i)

private theorem reflected_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E4) :
    ContDiff ℝ ∞ (reflected f x) :=
  hf.comp ((contDiff_const (c := x)).sub contDiff_id)

private theorem reflected_compact {f : E4 → ℝ} (hf : HasCompactSupport f) (x : E4) :
    HasCompactSupport (reflected f x) :=
  hf.comp_homeomorph (Homeomorph.subLeft x)

private theorem reflected_derivative {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (x y : E4) (i : Fin 4) : D (reflected f x) i y = -D f i (x - y) := by
  have hArg : HasFDerivAt (fun z : E4 => x - z) (-(ContinuousLinearMap.id ℝ E4)) y :=
    (hasFDerivAt_id y).const_sub x
  have hChain := ((hf.differentiable (by simp) (x - y)).hasFDerivAt).comp y hArg
  change HasFDerivAt (reflected f x) _ y at hChain
  change fderiv ℝ (reflected f x) y (basis i) = -fderiv ℝ f (x - y) (basis i)
  rw [hChain.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]

private theorem reflected_zero_near_origin (f : E4 → ℝ) (x : E4) (hx : x ∉ tsupport f) :
    ∀ᶠ y : E4 in 𝓝 (0 : E4), reflected f x y = 0 := by
  have hMap : Continuous (fun y : E4 => x - y) := continuous_const.sub continuous_id
  have hTendsto : Tendsto (fun y : E4 => x - y) (𝓝 (0 : E4)) (𝓝 x) := by
    simpa only [sub_zero] using (hMap.continuousAt (x := (0 : E4))).tendsto
  have hNear : ∀ᶠ z : E4 in 𝓝 x, z ∉ tsupport f :=
    (isClosed_tsupport f).isOpen_compl.mem_nhds hx
  refine (hTendsto.eventually hNear).mono (fun y hy => ?_)
  change f (x - y) = 0
  exact image_eq_zero_of_notMem_tsupport hy

private theorem integral_directional_zero (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) (i : Fin 4) : (∫ y : E4, D f i y) = 0 := by
  let W (y : E4) := f y • basis i
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hW : ContDiff ℝ 1 W := hf1.smul contDiff_const
  have hWC : HasCompactSupport W := hCompact.smul_right (f' := fun _ : E4 => basis i)
  have hBasis (j : Fin 4) : inner ℝ (basis i) (basis j) = if i = j then 1 else 0 := by
    simpa only [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
  have hTrace (y : E4) :
      (∑ j : Fin 4, inner ℝ (fderiv ℝ W y (basis j)) (basis j)) = D f i y := by
    have hD : fderiv ℝ W y = (fderiv ℝ f y).smulRight (basis i) :=
      (((hf1.differentiable one_ne_zero y).hasFDerivAt).smul_const (basis i)).fderiv
    rw [hD]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, hBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, D]
  calc
    _ = ∫ y : E4, ∑ j : Fin 4, inner ℝ (fderiv ℝ W y (basis j)) (basis j) :=
      integral_congr_ae (Eventually.of_forall fun y => (hTrace y).symm)
    _ = 0 := KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
      W hW hWC

private theorem regularized_gradient_continuous (ε : ℝ) (hε : 0 < ε) (i : Fin 4) :
    Continuous (Gε ε i) := by
  have h := KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace.newton_regularized_potential_exact_laplacian
    ε hε
  have hPhi : ContDiff ℝ ∞ (Φε ε) := h.1
  have hDerivative : D (Φε ε) i = Gε ε i := funext (fun y => (h.2 y).1 i)
  rw [← hDerivative]
  exact (directional_smooth hPhi i).continuous

private theorem regularized_transfer (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hCompact : HasCompactSupport ψ) (i : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    (∫ y : E4, Gε ε i y * ψ y) = -(∫ y : E4, Φε ε y * D ψ i y) := by
  have hParent := KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationTrace.newton_regularized_potential_exact_laplacian
    ε hε
  have hΦ : ContDiff ℝ ∞ (Φε ε) := hParent.1
  let H (y : E4) := Φε ε y * ψ y
  have hH : ContDiff ℝ ∞ H := hΦ.mul hψ
  have hHC : HasCompactSupport H := hCompact.mul_left
  have hInt1 : Integrable (fun y : E4 => Gε ε i y * ψ y) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((regularized_gradient_continuous ε hε i).mul hψ.continuous) hCompact.mul_left
  have hInt2 : Integrable (fun y : E4 => Φε ε y * D ψ i y) volume :=
    Continuous.integrable_of_hasCompactSupport
      (hΦ.continuous.mul (directional_smooth hψ i).continuous) (directional_compact hCompact i).mul_left
  have hLaw (y : E4) : D H i y = Gε ε i y * ψ y + Φε ε y * D ψ i y := by
    have hGradient : fderiv ℝ (Φε ε) y (basis i) = Gε ε i y := (hParent.2 y).1 i
    change fderiv ℝ (fun z => Φε ε z * ψ z) y (basis i) = _
    rw [fderiv_fun_mul (hΦ.differentiable (by simp) y) (hψ.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul, hGradient, D]
    ring
  have hZero : (∫ y : E4, Gε ε i y * ψ y + Φε ε y * D ψ i y) = 0 := by
    calc
      _ = ∫ y : E4, D H i y := integral_congr_ae (Eventually.of_forall fun y => (hLaw y).symm)
      _ = 0 := integral_directional_zero H hH hHC i
  rw [integral_add hInt1 hInt2] at hZero
  linarith

run_cmd recordBoundary "EXACT_SMOOTH_REGULARIZED_DIRECTIONAL_TRANSFER_END"

private theorem gradient_continuousAt (i : Fin 4) {y : E4} (hy : y ≠ 0) :
    ContinuousAt (G i) y := by
  have hNum : Continuous (fun z : E4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hDen : Continuous (fun z : E4 => 2 * Real.pi ^ 2 * (‖z‖ ^ 2) ^ 2) :=
    continuous_const.mul ((continuous_norm.pow 2).pow 2)
  have hNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hNe : 2 * Real.pi ^ 2 * (‖y‖ ^ 2) ^ 2 ≠ 0 := by positivity
  exact hNum.continuousAt.div hDen.continuousAt hNe

private theorem gradient_test_integrable (ψ : E4 → ℝ) (hψ : Continuous ψ)
    (hC : HasCompactSupport ψ) (hNear : ∀ᶠ y in 𝓝 (0 : E4), ψ y = 0) (i : Fin 4) :
    Integrable (fun y : E4 => G i y * ψ y) volume := by
  have hContinuous : Continuous (fun y : E4 => G i y * ψ y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y = 0
    · subst y
      have hConst : ContinuousAt (fun _ : E4 => (0 : ℝ)) (0 : E4) := continuousAt_const
      apply hConst.congr
      filter_upwards [hNear] with z hz
      simp only [hz, mul_zero]
    · exact (gradient_continuousAt i hy).mul hψ.continuousAt
  exact hContinuous.integrable_of_hasCompactSupport hC.mul_left

private theorem regularized_gradient_tendsto (i : Fin 4) {y : E4} (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ => Gε ε i y) (𝓝 (0 : ℝ)) (𝓝 (G i y)) := by
  have hNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hDen : Continuous (fun ε : ℝ => 2 * Real.pi ^ 2 * (‖y‖ ^ 2 + ε ^ 2) ^ 2) :=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).pow 2)
  have hNe : 2 * Real.pi ^ 2 * (‖y‖ ^ 2 + (0 : ℝ) ^ 2) ^ 2 ≠ 0 := by positivity
  have hAt : ContinuousAt (fun ε : ℝ => Gε ε i y) (0 : ℝ) :=
    continuousAt_const.div hDen.continuousAt hNe
  simpa only [Gε, G, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hAt.tendsto

private theorem regularized_gradient_bound (ε : ℝ) (i : Fin 4) {y : E4} (hy : y ≠ 0) :
    ‖Gε ε i y‖ ≤ ‖G i y‖ := by
  have hNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hPos : 0 < 2 * Real.pi ^ 2 * (‖y‖ ^ 2) ^ 2 := by positivity
  have hPosε : 0 < 2 * Real.pi ^ 2 * (‖y‖ ^ 2 + ε ^ 2) ^ 2 := by positivity
  have hBase : ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 + ε ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg ε)
  have hDen : 2 * Real.pi ^ 2 * (‖y‖ ^ 2) ^ 2 ≤
      2 * Real.pi ^ 2 * (‖y‖ ^ 2 + ε ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hBase 2) (by positivity)
  simp only [Real.norm_eq_abs, Gε, G, abs_div, abs_of_pos hPos, abs_of_pos hPosε]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hPos hDen

private theorem regularized_gradient_test_limit (ψ : E4 → ℝ)
    (hψ : Continuous ψ) (i : Fin 4) (hInt : Integrable (fun y : E4 => G i y * ψ y) volume) :
    Tendsto (fun ε : ℝ => ∫ y : E4, Gε ε i y * ψ y)
      (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (∫ y : E4, G i y * ψ y)) := by
  have hPositive : ∀ᶠ ε : ℝ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), ε ∈ Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun y : E4 => ‖G i y * ψ y‖)
  · filter_upwards [hPositive] with ε hε
    exact ((regularized_gradient_continuous ε hε i).mul hψ).aestronglyMeasurable
  · apply Eventually.of_forall
    intro ε
    filter_upwards [(volume : Measure E4).ae_ne 0] with y hy
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (regularized_gradient_bound ε i hy) (norm_nonneg _)
  · exact hInt.norm
  · filter_upwards [(volume : Measure E4).ae_ne 0] with y hy
    exact ((regularized_gradient_tendsto i hy).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds

private theorem gradient_transfer (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hC : HasCompactSupport ψ) (hNear : ∀ᶠ y in 𝓝 (0 : E4), ψ y = 0) (i : Fin 4) :
    Integrable (fun y : E4 => G i y * ψ y) volume ∧
      (∫ y : E4, G i y * ψ y) = -(∫ y : E4, Φ y * D ψ i y) := by
  have hInt := gradient_test_integrable ψ hψ.continuous hC hNear i
  have hLimitG := regularized_gradient_test_limit ψ hψ.continuous i hInt
  have hParent :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit.newton_potential_local_integrability_and_test_limit
  have hLimitΦ := (hParent.2 (D ψ i) (directional_smooth hψ i).continuous (directional_compact hC i)).2.2
  have hMatch :
      (fun ε : ℝ => -(∫ y : E4, Φε ε y * D ψ i y)) =ᶠ[𝓝[Ioi (0 : ℝ)] (0 : ℝ)]
        fun ε : ℝ => ∫ y : E4, Gε ε i y * ψ y := by
    have hPositive : ∀ᶠ ε : ℝ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), ε ∈ Ioi (0 : ℝ) :=
      self_mem_nhdsWithin
    filter_upwards [hPositive] with ε hε
    exact (regularized_transfer ψ hψ hC i ε hε).symm
  have hLimitNeg : Tendsto (fun ε : ℝ => -(∫ y : E4, Φε ε y * D ψ i y))
      (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (-(∫ y : E4, Φ y * D ψ i y))) :=
    hLimitΦ.neg
  exact ⟨hInt, tendsto_nhds_unique hLimitG (hLimitNeg.congr' hMatch)⟩

run_cmd recordBoundary "TRUE_OFF_ORIGIN_GRADIENT_DOMINATED_LIMIT_END"

private theorem gradient_off_support (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hC : HasCompactSupport f) (x : E4) (hx : x ∉ tsupport f) (i : Fin 4) :
    Integrable (fun z : E4 => G i (x - z) * f z) volume ∧
      D (U f) i x = ∫ z : E4, G i (x - z) * f z := by
  let ψ := reflected f x
  obtain ⟨hInt, hTransfer⟩ :=
    gradient_transfer ψ (reflected_smooth hf x) (reflected_compact hC x)
      (reflected_zero_near_origin f x hx) i
  have hParent :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
      f hf hC
  have hDerivative : D (U f) i x = ∫ y : E4, Φ y * D f i (x - y) :=
    ((hParent.2 x).2.1 i).2
  have hReflected : D (U f) i x = ∫ y : E4, G i y * ψ y := by
    calc
      _ = ∫ y : E4, Φ y * D f i (x - y) := hDerivative
      _ = ∫ y : E4, -(Φ y * D ψ i y) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun y => ?_
        change Φ y * D f i (x - y) = -(Φ y * D (reflected f x) i y)
        rw [reflected_derivative hf x y i, mul_neg, neg_neg]
      _ = -(∫ y : E4, Φ y * D ψ i y) := integral_neg _
      _ = _ := hTransfer.symm
  let k (z : E4) := G i (x - z) * f z
  have hComp : k ∘ (fun y : E4 => x - y) = fun y => G i y * ψ y := by
    funext y
    have hInvolution : x - (x - y) = y := by abel
    simp only [Function.comp_apply, k, hInvolution, ψ, reflected]
  have hPreserve : MeasurePreserving (fun y : E4 => x - y) (volume : Measure E4) volume :=
    (volume : Measure E4).measurePreserving_sub_left x
  have hEmb : MeasurableEmbedding (fun y : E4 => x - y) := measurableEmbedding_subLeft x
  have hkInt : Integrable k volume := by
    apply (hPreserve.integrable_comp_emb hEmb).mp
    rw [hComp]
    exact hInt
  refine ⟨hkInt, hReflected.trans ?_⟩
  have hIntegral : (∫ y : E4, (k ∘ (fun y : E4 => x - y)) y) = ∫ z : E4, k z :=
    hPreserve.integral_comp hEmb k
  rw [hComp] at hIntegral
  exact hIntegral

run_cmd recordBoundary "ORIGINAL_NEWTON_REFLECTED_GRADIENT_FORMULA_END"

private theorem gradient_size (i : Fin 4) {z : E4} (hz : z ≠ 0) :
    |G i z| ≤ (1 / (2 * Real.pi ^ 2)) / ‖z‖ ^ 3 := by
  have hNorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hDen : 0 < 2 * Real.pi ^ 2 * (‖z‖ ^ 2) ^ 2 := by positivity
  have hCoordinate : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  calc
    |G i z| = |z i| / (2 * Real.pi ^ 2 * (‖z‖ ^ 2) ^ 2) := by
      simp only [G, abs_div, abs_of_pos hDen]
    _ ≤ ‖z‖ / (2 * Real.pi ^ 2 * (‖z‖ ^ 2) ^ 2) :=
      div_le_div_of_nonneg_right hCoordinate hDen.le
    _ = _ := by field_simp [hNorm.ne', Real.pi_ne_zero]

private theorem far_gradient_decay (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) (R : ℝ) (hR : 0 < R)
    (hSupport : tsupport f ⊆ Metric.closedBall (0 : E4) R)
    (x : E4) (hx : 2 * R ≤ ‖x‖) (i : Fin 4) :
    |D (U f) i x| ≤ (8 / (2 * Real.pi ^ 2)) * (∫ z : E4, |f z|) / ‖x‖ ^ 3 := by
  have hxPos : 0 < ‖x‖ := by linarith
  have hxOff : x ∉ tsupport f := by
    intro hxIn
    have hxR : ‖x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupport hxIn
    linarith
  obtain ⟨hInt, hValue⟩ := gradient_off_support f hf hCompact x hxOff i
  let c : ℝ := (8 / (2 * Real.pi ^ 2)) / ‖x‖ ^ 3
  have hBound (z : E4) : |G i (x - z) * f z| ≤ c * |f z| := by
    by_cases hz : z ∈ tsupport f
    · have hzR : ‖z‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hSupport hz
      have hDistance : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
      have hNonzero : x - z ≠ 0 := by
        apply norm_pos_iff.mp
        linarith
      have hPow : (‖x‖ / 2) ^ 3 ≤ ‖x - z‖ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hDistance 3
      have hReciprocal : (1 / (2 * Real.pi ^ 2)) / ‖x - z‖ ^ 3 ≤
          (1 / (2 * Real.pi ^ 2)) / (‖x‖ / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
      have hScale : (1 / (2 * Real.pi ^ 2)) / (‖x‖ / 2) ^ 3 = c := by
        unfold c
        field_simp [hxPos.ne', Real.pi_ne_zero]
        ring
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((gradient_size i hNonzero).trans (hReciprocal.trans_eq hScale)) (abs_nonneg _)
    · have hzZero : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hzZero]
  have hFint : Integrable (fun z : E4 => |f z|) volume :=
    (hf.continuous.integrable_of_hasCompactSupport hCompact).abs
  rw [hValue]
  calc
    |∫ z : E4, G i (x - z) * f z| ≤ ∫ z : E4, |G i (x - z) * f z| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : E4, c * |f z| := integral_mono hInt.abs (hFint.const_mul c) hBound
    _ = _ := by
      rw [integral_const_mul]
      unfold c
      ring

run_cmd recordBoundary "EXACT_INVERSE_CUBE_GRADIENT_TAIL_END"

theorem original_newton_gradient_convolution_off_support :
    ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y);
      let G := fun (i : Fin 4) (x : E4) => x i / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2);
      (∀ x : E4, x ∉ tsupport f → ∀ i : Fin 4,
        Integrable (fun z : E4 => G i (x - z) * f z) volume ∧
        D u i x = ∫ z : E4, G i (x - z) * f z) ∧
      ∀ R : ℝ, 0 < R → tsupport f ⊆ Metric.closedBall (0 : E4) R →
        ∀ x : E4, 2 * R ≤ ‖x‖ → ∀ i : Fin 4,
          |D u i x| ≤ (8 / (2 * Real.pi ^ 2)) * (∫ z : E4, |f z|) / ‖x‖ ^ 3 := by
  intro f hf hCompact Φ D u G
  exact ⟨gradient_off_support f hf hCompact, far_gradient_decay f hf hCompact⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientOffSupport
