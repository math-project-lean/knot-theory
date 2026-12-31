import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDivCurlEnergy

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroUnitBallFieldsSatisfyEuclideanDivCurlEnergy

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B944:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0c1c1d376a78_B944_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev ball : Set E := Metric.ball 0 1
private abbrev closedBall : Set E := Metric.closedBall 0 1
private abbrev sphere : Set E := Metric.sphere 0 1
private abbrev μ : Measure E := volume.restrict ball
private abbrev b := S4StereographicMetric.basis

private def divergence (W : E → E) (x : E) : ℝ :=
  ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (b i)) (b i)

private theorem column_expansion (v : E) :
    (∑ i : Fin 4, inner ℝ v (b i) • b i) = v := by
  calc
    _ = ∑ i : Fin 4, inner ℝ (b i) v • b i := by
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm v]
    _ = _ := by
      simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' v

private theorem linear_column_expansion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (v : E) :
    L v = ∑ i : Fin 4, inner ℝ v (b i) • L (b i) := by
  conv_lhs => rw [← column_expansion v]
  simp only [map_sum, map_smul]

private theorem inner_column (i : Fin 4) (v : E) :
    inner ℝ v (b i) = innerSL ℝ (b i) v := real_inner_comm _ _

private theorem continuous_divergence {U : Set E} (hU : IsOpen U)
    {W : E → E} (hW : ContDiffOn ℝ 1 W U) :
    ContinuousOn (divergence W) U := by
  unfold divergence
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    (((hW.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).inner
      continuousOn_const)

private theorem integrable_ball_of_continuousOn {f : E → ℝ}
    (hf : ContinuousOn f closedBall) : Integrable f μ :=
  (hf.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall

private theorem eventually_strict_radial_near_sphere {U : Set E} (hU : IsOpen U)
    (hKU : closedBall ⊆ U) {w : E → ℝ} (hw : ContinuousOn w U)
    (hpos : ∀ x ∈ sphere, 0 < w x) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedBall, 1 - ‖x‖ ^ 2 < δ → 0 < w x := by
  let good := U ∩ w ⁻¹' Ioi (0 : ℝ)
  let bad := closedBall \ good
  have hGood : IsOpen good := hw.isOpen_inter_preimage hU isOpen_Ioi
  have hBad : IsCompact bad := (isCompact_closedBall (0 : E) 1).diff hGood
  have hSphereGood (x : E) (hx : x ∈ sphere) : x ∈ good :=
    ⟨hKU (Metric.sphere_subset_closedBall hx), hpos x hx⟩
  by_cases hne : bad.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hBad.exists_isMaxOn hne continuous_norm.continuousOn
    have hNormZ : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hZ : ‖z‖ < 1 := lt_of_le_of_ne hNormZ fun he =>
      hz.2 (hSphereGood z (by simpa only [Metric.mem_sphere, dist_zero_right] using he))
    have hδ : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    refine ⟨1 - ‖z‖ ^ 2, hδ, fun x hx hxδ => ?_⟩
    by_contra! hnot
    have hxBad : x ∈ bad := ⟨hx, fun h => not_lt_of_ge hnot h.2⟩
    have hLe : ‖x‖ ≤ ‖z‖ := hmax hxBad
    have hp : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hLe _
    linarith
  · refine ⟨1, zero_lt_one, fun x hx _ => ?_⟩
    by_contra! hnot
    exact hne ⟨x, hx, fun h => not_lt_of_ge hnot h.2⟩

private def epsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

private theorem epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private def parameter (n : ℕ) (x : E) : ℝ := (1 - ‖x‖ ^ 2) / epsilon n - 1

private def cutoff (n : ℕ) (x : E) : ℝ := Real.smoothTransition (parameter n x)

private theorem cutoff_contDiff (n : ℕ) : ContDiff ℝ 1 (cutoff n) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _).sub contDiff_const)

private theorem cutoff_derivative (n : ℕ) (x v : E) :
    fderiv ℝ (cutoff n) x v =
      deriv Real.smoothTransition (parameter n x) * (-(2 / epsilon n) * inner ℝ v x) := by
  have hp := (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (R := ℝ) ((epsilon n)⁻¹ : ℝ)).sub_const (1 : ℝ)
  have hp' : HasFDerivAt (parameter n) ((epsilon n)⁻¹ • (0 - (2 : ℕ) • innerSL ℝ x)) x := by
    rw [show parameter n = fun y => (epsilon n)⁻¹ * (1 - ‖y‖ ^ 2) - 1 from by
      funext y
      unfold parameter
      rw [div_eq_inv_mul]]
    exact hp
  have ht : DifferentiableAt ℝ Real.smoothTransition (parameter n x) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _
  have h := ht.hasDerivAt.hasFDerivAt.comp x hp'
  have he := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ (cutoff n) x v = _ at he
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, zero_sub, neg_apply, two_nsmul, add_apply, innerSL_apply_apply,
    smul_eq_mul, div_eq_mul_inv]
  rw [real_inner_comm x v]
  ring

private theorem cutoff_zero_on_outer (n : ℕ) {x : E} (hx : 1 - ‖x‖ ^ 2 ≤ epsilon n) :
    cutoff n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  unfold parameter
  exact sub_nonpos.mpr ((div_le_iff₀ (epsilon_pos n)).mpr (by simpa only [one_mul] using hx))

private theorem cutoff_one_on_inner (n : ℕ) {x : E} (hx : 2 * epsilon n ≤ 1 - ‖x‖ ^ 2) :
    cutoff n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold parameter
  have h := (le_div_iff₀ (epsilon_pos n)).mpr hx
  linarith

private theorem cutoff_field_zero_near_outer (n : ℕ) (W : E → E) {x : E}
    (hx : x ∉ ball) : (fun z => cutoff n z • W z) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hx' : 1 ≤ ‖x‖ := le_of_not_gt fun h => hx (by simpa only [Metric.mem_ball, dist_zero_right] using h)
  have hNeg : 1 - ‖x‖ ^ 2 < epsilon n := by nlinarith [epsilon_pos n, sq_nonneg (‖x‖ - 1)]
  have hc : Continuous (fun z : E => 1 - ‖z‖ ^ 2) :=
    continuous_const.sub (continuous_norm.pow 2)
  filter_upwards [(hc.continuousAt (x := x)).eventually (Iio_mem_nhds hNeg)] with z hz
  rw [cutoff_zero_on_outer n hz.le, zero_smul]

private theorem cutoff_field_compact_contDiff {U : Set E} (hU : IsOpen U)
    (hKU : closedBall ⊆ U) (W : E → E) (hW : ContDiffOn ℝ 1 W U) (n : ℕ) :
    ContDiff ℝ 1 (fun z => cutoff n z • W z) ∧ HasCompactSupport (fun z => cutoff n z • W z) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (cutoff_contDiff n).contDiffAt.smul (hW.contDiffAt (hU.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (cutoff_field_zero_near_outer n W fun hb => hx (hKU (Metric.ball_subset_closedBall hb)))
  · change IsCompact (tsupport (fun z => cutoff n z • W z))
    apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hnot
    have hBall : x ∉ ball := fun hb => hnot (Metric.ball_subset_closedBall hb)
    exact hx (cutoff_field_zero_near_outer n W hBall).eq_of_nhds

private theorem divergence_smul {W : E → E} {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hW : DifferentiableAt ℝ W x) :
    divergence (fun z => f z • W z) x =
      f x * divergence W x + fderiv ℝ f x (W x) := by
  unfold divergence
  rw [fderiv_fun_smul hf hW]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_left, inner_add_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [linear_column_expansion (fderiv ℝ f x) (W x)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

private theorem cutoff_divergence_le {U : Set E} (hU : IsOpen U) {W : E → E}
    (hW : ContDiffOn ℝ 1 W U) {δ : ℝ}
    (hNear : ∀ x ∈ closedBall, 1 - ‖x‖ ^ 2 < δ → 0 < inner ℝ (W x) x)
    (n : ℕ) (hn : 2 * epsilon n < δ) (x : E) (hx : x ∈ U) (hxK : x ∈ closedBall) :
    divergence (fun z => cutoff n z • W z) x ≤ cutoff n x * divergence W x := by
  have hDiff : DifferentiableAt ℝ W x :=
    ((hW.differentiableOn (by decide)) x hx).differentiableAt (hU.mem_nhds hx)
  have hDiv := divergence_smul ((cutoff_contDiff n).differentiable (by decide) x) hDiff
  rw [hDiv, add_le_iff_nonpos_right]
  by_cases hs : 1 - ‖x‖ ^ 2 < δ
  · have hA := Real.smoothTransition.monotone.deriv_nonneg (x := parameter n x)
    have hB : 0 ≤ 2 / epsilon n := div_nonneg (by norm_num) (epsilon_pos n).le
    rw [cutoff_derivative]
    exact mul_nonpos_of_nonneg_of_nonpos hA (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hB) (hNear x hxK hs).le)
  · have hc : Continuous (fun z : E => 1 - ‖z‖ ^ 2) := continuous_const.sub (continuous_norm.pow 2)
    have hh : cutoff n =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [(hc.continuousAt (x := x)).eventually
        (Ioi_mem_nhds (hn.trans_le (le_of_not_gt hs)))] with z hz
      exact cutoff_one_on_inner n hz.le
    rw [hh.fderiv_eq, fderiv_fun_const]
    change (0 : E →L[ℝ] ℝ) (W x) ≤ 0
    rw [zero_apply]

private theorem integrals_of_cutoff_tendsto {f : E → ℝ}
    (hf : ContinuousOn f closedBall) :
    Tendsto (fun n => ∫ x, cutoff n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let shell (n : ℕ) := ball ∩ {x : E | 1 - ‖x‖ ^ 2 < 2 * epsilon n}
  have hMeas (n : ℕ) : MeasurableSet (shell n) :=
    Metric.isOpen_ball.measurableSet.inter
      (isOpen_lt (continuous_const.sub (continuous_norm.pow 2)) continuous_const).measurableSet
  have hAnti : Antitone shell := by
    intro n m hnm x hx
    have he : epsilon m ≤ epsilon n :=
      one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr hnm) le_rfl)
    exact ⟨hx.1, hx.2.trans_le (mul_le_mul_of_nonneg_left he (by norm_num))⟩
  have hEps : Tendsto (fun n => (2 : ℝ) * epsilon n) atTop (𝓝 0) := by
    simpa only [mul_zero] using epsilon_tendsto.const_mul (2 : ℝ)
  have hEmpty : ⋂ n, shell n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [Set.mem_iInter] at hx
    have hxN : ‖x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using (hx 0).1
    have hg : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    obtain ⟨n, hn⟩ := (hEps.eventually (Iio_mem_nhds hg)).exists
    exact (not_lt_of_ge hn.le) (hx n).2
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hMu : Tendsto (fun n => μ (shell n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hMeas n).nullMeasurableSet)
      hAnti ⟨0, (measure_lt_top μ _).ne⟩
    rw [hEmpty, measure_empty] at h
    exact h
  have hReal : Tendsto (fun n => μ.real (shell n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hMu
    rw [ENNReal.toReal_zero] at h
    exact h
  obtain ⟨z, _, hMax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, by simp⟩ hf.norm
  let M := ‖f z‖
  have hMBound : Tendsto (fun n => M * μ.real (shell n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hReal.const_mul M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hMBound
  have hfInt := integrable_ball_of_continuousOn hf
  have hCutInt : Integrable (fun x => cutoff n x * f x) μ :=
    integrable_ball_of_continuousOn ((cutoff_contDiff n).continuous.continuousOn.mul hf)
  let error := fun x => cutoff n x * f x - f x
  have hEq : (∫ x, error x ∂μ) = ∫ x in shell n, error x ∂μ := by
    rw [← integral_indicator (hMeas n)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    by_cases hm : x ∈ shell n
    · exact (Set.indicator_of_mem hm _).symm
    · rw [Set.indicator_of_notMem hm]
      have he : 2 * epsilon n ≤ 1 - ‖x‖ ^ 2 := le_of_not_gt fun hs => hm ⟨hx,hs⟩
      simp only [error, cutoff_one_on_inner n he, one_mul, sub_self]
  rw [← integral_sub hCutInt hfInt, hEq]
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _)
  filter_upwards [ae_restrict_mem (hMeas n)] with x hx
  have hAt : ‖f x‖ ≤ M := hMax (Metric.ball_subset_closedBall hx.1)
  have h0 : 0 ≤ cutoff n x := Real.smoothTransition.nonneg _
  have h1 : cutoff n x ≤ 1 := Real.smoothTransition.le_one _
  have hCoeff : ‖cutoff n x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith
  change ‖cutoff n x * f x - f x‖ ≤ M
  rw [← sub_one_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hCoeff).trans hAt

private theorem strict_flux_divergence {U : Set E} (hU : IsOpen U) (hKU : closedBall ⊆ U)
    (W : E → E) (hW : ContDiffOn ℝ 1 W U)
    (hPos : ∀ x ∈ sphere, 0 < inner ℝ (W x) x) :
    0 ≤ ∫ x, divergence W x ∂μ := by
  obtain ⟨δ, hδ, hNear⟩ :=
    eventually_strict_radial_near_sphere hU hKU (hW.continuousOn.inner continuousOn_id) hPos
  have hInt := integrable_ball_of_continuousOn ((continuous_divergence hU hW).mono hKU)
  have hCutInt (n : ℕ) : Integrable (fun x => cutoff n x * divergence W x) μ :=
    integrable_ball_of_continuousOn ((cutoff_contDiff n).continuous.continuousOn.mul
      ((continuous_divergence hU hW).mono hKU))
  have hEps : Tendsto (fun n => (2 : ℝ) * epsilon n) atTop (𝓝 0) := by
    simpa only [mul_zero] using epsilon_tendsto.const_mul (2 : ℝ)
  have hSigns : ∀ᶠ n in atTop, 0 ≤ ∫ x, cutoff n x * divergence W x ∂μ := by
    filter_upwards [hEps.eventually (Iio_mem_nhds hδ)] with n hn
    let Wn : E → E := fun z => cutoff n z • W z
    obtain ⟨hd, hs⟩ := cutoff_field_compact_contDiff hU hKU W hW n
    have hZero : (∫ x, divergence Wn x ∂μ) = 0 := by
      change (∫ x in ball, divergence Wn x) = 0
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      have hEq : ball.indicator (divergence Wn) = divergence Wn := by
        funext x
        by_cases hx : x ∈ ball
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx]
          have hF := (cutoff_field_zero_near_outer n W hx).fderiv_eq (𝕜 := ℝ)
          change fderiv ℝ Wn x = fderiv ℝ (fun _ : E => (0 : E)) x at hF
          simp only [divergence, hF, fderiv_fun_const, Pi.zero_apply, zero_apply,
            inner_zero_left, Finset.sum_const_zero]
      rw [hEq]
      exact S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport Wn hd hs
    have hIntWn : Integrable (divergence Wn) μ :=
      integrable_ball_of_continuousOn ((continuous_divergence isOpen_univ hd.contDiffOn).mono (subset_univ _))
    rw [← hZero]
    apply integral_mono_ae hIntWn (hCutInt n)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact cutoff_divergence_le hU hW hNear n hn x
      (hKU (Metric.ball_subset_closedBall hx)) (Metric.ball_subset_closedBall hx)
  exact ge_of_tendsto
    (integrals_of_cutoff_tendsto ((continuous_divergence hU hW).mono hKU)) hSigns

private theorem divergence_nonnegative {U : Set E} (hU : IsOpen U) (hKU : closedBall ⊆ U)
    (W : E → E) (hW : ContDiffOn ℝ 1 W U)
    (hPos : ∀ x ∈ sphere, 0 ≤ inner ℝ (W x) x) :
    Integrable (divergence W) μ ∧ 0 ≤ ∫ x, divergence W x ∂μ := by
  have hWInt := integrable_ball_of_continuousOn ((continuous_divergence hU hW).mono hKU)
  have hIdInt : Integrable (divergence id) μ :=
    integrable_ball_of_continuousOn ((continuous_divergence hU contDiff_id.contDiffOn).mono hKU)
  refine ⟨hWInt,?_⟩
  have hBound (t : ℝ) (ht : 0 < t) :
      0 ≤ (∫ x, divergence W x ∂μ) + t * (∫ x, divergence id x ∂μ) := by
    let Wt := fun x : E => W x + t • x
    have hWt : ContDiffOn ℝ 1 Wt U := hW.add (contDiff_id.contDiffOn.const_smul t)
    have hStrict : ∀ x ∈ sphere, 0 < inner ℝ (Wt x) x := by
      intro x hx
      have hxN : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
      simp only [Wt, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hxN, one_pow, mul_one]
      exact add_pos_of_nonneg_of_pos (hPos x hx) ht
    have hI := strict_flux_divergence hU hKU Wt hWt hStrict
    have hDiv : ∀ x ∈ U, divergence Wt x = divergence W x + t * divergence id x := by
      intro x hx
      have hD : DifferentiableAt ℝ W x :=
        ((hW.differentiableOn (by decide)) x hx).differentiableAt (hU.mem_nhds hx)
      have hF := hD.hasFDerivAt.add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
      unfold divergence
      have he : fderiv ℝ Wt x = fderiv ℝ W x + t • ContinuousLinearMap.id ℝ E := hF.fderiv
      rw [he]
      simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left,
        Finset.sum_add_distrib, ← Finset.mul_sum, fderiv_id]
    have hEq : (∫ x, divergence Wt x ∂μ) =
        ∫ x, divergence W x + t * divergence id x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hDiv x (hKU (Metric.ball_subset_closedBall hx))
    rw [hEq, integral_add hWInt (hIdInt.const_mul t), integral_const_mul] at hI
    exact hI
  have hConv : Tendsto (fun n => (∫ x, divergence W x ∂μ) +
      epsilon n * (∫ x, divergence id x ∂μ)) atTop (𝓝 (∫ x, divergence W x ∂μ)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add
      (epsilon_tendsto.mul_const (∫ x, divergence id x ∂μ))
  exact ge_of_tendsto hConv (Eventually.of_forall fun n => hBound (epsilon n) (epsilon_pos n))

run_cmd recordBoundary "ACTUAL_UNIT_BALL_OUTWARD_FLUX_SIGN"

private theorem divergence_zero {U : Set E} (hU : IsOpen U) (hKU : closedBall ⊆ U)
    (W : E → E) (hW : ContDiffOn ℝ 1 W U)
    (hTrace : ∀ x ∈ sphere, inner ℝ (W x) x = 0) :
    (∫ x, divergence W x ∂μ) = 0 := by
  have hPos := (divergence_nonnegative hU hKU W hW (fun x hx => (hTrace x hx).ge)).2
  have hNeg := (divergence_nonnegative hU hKU (fun x => -W x) hW.neg
    (fun x hx => by rw [inner_neg_left, hTrace x hx, neg_zero])).2
  have hEq : divergence (fun x => -W x) = fun x => -divergence W x := by
    funext x
    simp only [divergence, fderiv_fun_neg, neg_apply, inner_neg_left, Finset.sum_neg_distrib]
  rw [hEq, integral_neg] at hNeg
  linarith

private theorem normal_derivative_of_tangency {v : E → E} (x : E) (hx : x ∈ sphere)
    (hv : DifferentiableAt ℝ v x) (hTangency : ∀ z ∈ sphere, inner ℝ (v z) z = 0) :
    inner ℝ (fderiv ℝ v x (v x)) x = -‖v x‖ ^ 2 := by
  let u : ℝ → E := fun t => x + t • v x
  have hu0 : u 0 = x := by simp [u]
  have hxNorm : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hu : HasDerivAt u (v x) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (v x)).const_add x
    rw [one_smul] at h
    exact h
  let q : ℝ → ℝ := fun t => ‖u t‖ ^ 2
  have hq0 : q 0 = 1 := by simp only [q, hu0, hxNorm, one_pow]
  have hq : HasDerivAt q 0 0 := by
    have h := hu.norm_sq
    rw [hu0, real_inner_comm (v x) x, hTangency x hx, mul_zero] at h
    exact h
  have hRoot : HasDerivAt (fun t => Real.sqrt (q t)) 0 0 := by
    have h := (Real.hasDerivAt_sqrt (show q 0 ≠ 0 by rw [hq0]; exact one_ne_zero)).comp 0 hq
    rw [mul_zero] at h
    exact h
  have hInv : HasDerivAt (fun t => (Real.sqrt (q t))⁻¹) 0 0 := by
    have h := hRoot.inv (by rw [hq0, Real.sqrt_one]; exact one_ne_zero)
    rw [neg_zero, zero_div] at h
    exact h
  let p : ℝ → E := fun t => (Real.sqrt (q t))⁻¹ • u t
  have hp0 : p 0 = x := by simp only [p, hq0, hu0, Real.sqrt_one, inv_one, one_smul]
  have hp : HasDerivAt p (v x) 0 := by
    have h := hInv.smul hu
    rw [hq0, Real.sqrt_one, inv_one, zero_smul, one_smul, add_zero] at h
    exact h
  have hpSphere (t : ℝ) : p t ∈ sphere := by
    have huNorm : 0 < ‖u t‖ := by
      have hU : 1 ≤ ‖u t‖ ^ 2 := by
        dsimp only [u]
        rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (v x) x, hTangency x hx, hxNorm]
        nlinarith [sq_nonneg ‖t • v x‖]
      by_contra! hn
      have he : ‖u t‖ = 0 := le_antisymm hn (norm_nonneg _)
      norm_num [he] at hU
    change dist (p t) 0 = 1
    rw [dist_zero_right]
    unfold p q
    rw [Real.sqrt_sq (norm_nonneg (u t)), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr huNorm.le),
      inv_mul_cancel₀ huNorm.ne']
  have hvp : HasDerivAt (v ∘ p) (fderiv ℝ v x (v x)) 0 :=
    hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hInn := hvp.inner ℝ hp
  have hZero : (fun t => inner ℝ ((v ∘ p) t) (p t)) = fun _ => 0 :=
    funext fun t => hTangency (p t) (hpSphere t)
  rw [hZero] at hInn
  have hh := hInn.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [Function.comp_apply, hp0, real_inner_self_eq_norm_sq] at hh
  linarith

private def gradient (v : E → E) (x : E) (j i : Fin 4) : ℝ :=
  inner ℝ (fderiv ℝ v x (b j)) (b i)

private def curlEnergy (A : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4, (A j i - A i j) ^ 2

private theorem finite_curl_energy (A : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) =
      (∑ i : Fin 4, ∑ j : Fin 4, A i j * A j i) + curlEnergy A := by
  have hSwap : (∑ i : Fin 4, ∑ j : Fin 4, A j i ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2 := Finset.sum_comm
  have hExpand :
      (∑ i : Fin 4, ∑ j : Fin 4, (A i j - A j i) ^ 2) =
        (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) +
          (∑ i : Fin 4, ∑ j : Fin 4, A j i ^ 2) -
            2 * (∑ i : Fin 4, ∑ j : Fin 4, A i j * A j i) := by
    calc
      _ = (∑ i : Fin 4, ∑ j : Fin 4, (A i j ^ 2 + A j i ^ 2 - 2 * (A i j * A j i))) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold curlEnergy
  rw [hExpand, hSwap]
  ring

private theorem derivative_c1 {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 2 v U) : ContDiffOn ℝ 1 (fderiv ℝ v) U :=
  ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mp hv).2.2

private theorem gradient_c1 {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 2 v U) (j i : Fin 4) :
    ContDiffOn ℝ 1 (fun x => gradient v x j i) U :=
  ((derivative_c1 hU hv).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

private theorem divergence_c1 {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 2 v U) : ContDiffOn ℝ 1 (divergence v) U :=
  ContDiffOn.sum fun i (_ : i ∈ Finset.univ) => gradient_c1 hU hv i i

private def fluxField (v : E → E) (x : E) : E :=
  divergence v x • v x - fderiv ℝ v x (v x)

private theorem fluxField_c1 {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 2 v U) : ContDiffOn ℝ 1 (fluxField v) U := by
  have hv₁ := hv.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  exact ((divergence_c1 hU hv).smul hv₁).sub ((derivative_c1 hU hv).clm_apply hv₁)

private theorem fluxField_divergence {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 2 v U) (x : E) (hx : x ∈ U) :
    divergence (fluxField v) x =
      curlEnergy (gradient v x) + (divergence v x)^2 -
        ∑ j : Fin 4, ∑ i : Fin 4, (gradient v x j i)^2 := by
  let A := fderiv ℝ v x
  let H := fderiv ℝ (fderiv ℝ v) x
  have hvAt := hv.contDiffAt (hU.mem_nhds hx)
  have hvF : HasFDerivAt v A x := (hvAt.differentiableAt (by decide)).hasFDerivAt
  have hHF : HasFDerivAt (fderiv ℝ v) H x :=
    (((derivative_c1 hU hv).contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
  have hDivF : HasFDerivAt (divergence v) (fderiv ℝ (divergence v) x) x :=
    (((divergence_c1 hU hv).contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
  have hSymm := hvAt.isSymmSndFDerivAt (by simp)
  have hDeriv (w : E) :
      fderiv ℝ (fluxField v) x w =
        divergence v x • A w + (fderiv ℝ (divergence v) x w) • v x -
          (A (A w) + H w (v x)) := by
    have h : fderiv ℝ (fluxField v) x = _ :=
      ((hDivF.smul hvF).sub (hHF.clm_apply hvF)).fderiv
    rw [h]
    simp only [sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rfl
  have hTraceH (w : E) :
      fderiv ℝ (divergence v) x w = ∑ i : Fin 4, inner ℝ (H w (b i)) (b i) := by
    let D (i : Fin 4) : E →L[ℝ] ℝ := (innerSL ℝ (b i)).comp
      ((ContinuousLinearMap.apply ℝ E (b i)).comp H)
    have hEach (i : Fin 4) :
        HasFDerivAt (fun z => inner ℝ (fderiv ℝ v z (b i)) (b i)) (D i) x := by
      have h := (innerSL ℝ (b i)).hasFDerivAt.comp x
        ((ContinuousLinearMap.apply ℝ E (b i)).hasFDerivAt.comp x hHF)
      have he : (fun z => inner ℝ (fderiv ℝ v z (b i)) (b i)) =
          fun z => innerSL ℝ (b i) (fderiv ℝ v z (b i)) :=
        funext fun z => inner_column i (fderiv ℝ v z (b i))
      rw [he]
      exact h
    have h : fderiv ℝ (divergence v) x = ∑ i : Fin 4, D i :=
      (HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hEach i)).fderiv
    rw [h, sum_apply]
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, inner_column]
  have hSymmTrace :
      (∑ i : Fin 4, inner ℝ (H (b i) (v x)) (b i)) = fderiv ℝ (divergence v) x (v x) := by
    rw [hTraceH]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => inner ℝ z (b i)) (hSymm.eq (b i) (v x))
  have hDivTerms :
      (∑ i : Fin 4, fderiv ℝ (divergence v) x (b i) * inner ℝ (v x) (b i)) =
        fderiv ℝ (divergence v) x (v x) := by
    rw [linear_column_expansion (fderiv ℝ (divergence v) x) (v x)]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hCross :
      (∑ i : Fin 4, inner ℝ (A (A (b i))) (b i)) =
        ∑ i : Fin 4, ∑ j : Fin 4, gradient v x i j * gradient v x j i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_column]
    change ((innerSL ℝ (b i)).comp A) (A (b i)) = _
    rw [linear_column_expansion]
    simp only [smul_eq_mul, ContinuousLinearMap.comp_apply, ← inner_column, gradient]
    rfl
  have hExpanded :
      divergence (fluxField v) x = (divergence v x)^2 -
        (∑ i : Fin 4, ∑ j : Fin 4, gradient v x i j * gradient v x j i) := by
    conv_lhs => unfold divergence
    simp only [hDeriv, inner_add_left, inner_sub_left, real_inner_smul_left, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hDivTerms, hSymmTrace, hCross]
    change divergence v x * divergence v x + _ - (_ + _) = _
    ring
  rw [hExpanded, finite_curl_energy (gradient v x)]
  ring

run_cmd recordBoundary "ACTUAL_TANGENCY_DERIVATIVE_AND_FINITE_DIV_CURL"

set_option linter.unusedTactic false in
theorem the_same_original_normal_zero_field_controls_its_full_gradient_by_div_curl :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let K := Metric.closedBall (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let div := fun (W : E4 → E4) (x : E4) =>
    ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (b i)) (b i);
  let grad := fun (v : E4 → E4) (x : E4) (j i : Fin 4) =>
    inner ℝ (fderiv ℝ v x (b j)) (b i);
  ∀ U : Set E4, IsOpen U → K ⊆ U →
    (∀ W : E4 → E4, ContDiffOn ℝ 1 W U →
      (∀ x ∈ S, 0 ≤ inner ℝ (W x) x) →
      Integrable (div W) μ ∧ 0 ≤ ∫ x : E4, div W x ∂μ) ∧
    ∀ v : E4 → E4, ContDiffOn ℝ 2 v U →
      (∀ x ∈ S, inner ℝ (v x) x = 0) →
      let dn := fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, (grad v x j i)^2;
      let cv := fun x : E4 => (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4,
        (grad v x j i - grad v x i j)^2;
      Integrable dn μ ∧ Integrable cv μ ∧ Integrable (fun x => (div v x)^2) μ ∧
      (∫ x : E4, dn x ∂μ) ≤ (∫ x : E4, cv x + (div v x)^2 ∂μ) ∧
      (∫ x : E4, div v x ∂μ) = 0 ∧
      ∀ i : Fin 4,
        (∫ x : E4, inner ℝ (v x) (b i) ∂μ) =
        -(∫ x : E4, inner ℝ x (b i) * div v x ∂μ) := by
  intro E4 B K S μ b div grad U hU hKU
  refine ⟨fun W hW hSign => divergence_nonnegative hU hKU W hW hSign, ?_⟩
  intro v hv hTan dn cv
  have hv₁ := hv.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have hGrad (j i : Fin 4) : ContinuousOn (fun x => grad v x j i) U :=
    (gradient_c1 hU hv j i).continuousOn
  have hIntDn : Integrable dn μ := by
    apply integrable_ball_of_continuousOn
    exact (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun i _ => (hGrad j i).pow 2).mono hKU
  have hIntCv : Integrable cv μ := by
    apply integrable_ball_of_continuousOn
    exact (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun i _ => ((hGrad j i).sub (hGrad i j)).pow 2)).mono hKU
  have hIntDivSq : Integrable (fun x => (div v x)^2) μ :=
    integrable_ball_of_continuousOn (((continuous_divergence hU hv₁).pow 2).mono hKU)
  have hFlux := fluxField_c1 hU hv
  have hSign : ∀ x ∈ S, 0 ≤ inner ℝ (fluxField v x) x := by
    intro x hx
    have hxU := hKU (Metric.sphere_subset_closedBall hx)
    have hdx : DifferentiableAt ℝ v x :=
      ((hv₁.differentiableOn (by decide)) x hxU).differentiableAt (hU.mem_nhds hxU)
    have hRead := normal_derivative_of_tangency x hx hdx hTan
    simp only [fluxField, inner_sub_left, real_inner_smul_left, hTan x hx, mul_zero, hRead,
      zero_sub, neg_neg, sq_nonneg]
  have hI := (divergence_nonnegative hU hKU (fluxField v) hFlux hSign).2
  have hEq :
      (∫ x, divergence (fluxField v) x ∂μ) =
        ∫ x, (cv x + (div v x)^2) - dn x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact fluxField_divergence hU hv x (hKU (Metric.ball_subset_closedBall hx))
  have hLe : (∫ x, dn x ∂μ) ≤ ∫ x, cv x + (div v x)^2 ∂μ := by
    change 0 ≤ ∫ x, divergence (fluxField v) x ∂μ at hI
    have hSub : (∫ x, (cv x + (div v x)^2) - dn x ∂μ) =
        (∫ x, cv x + (div v x)^2 ∂μ) - ∫ x, dn x ∂μ :=
      integral_sub (hIntCv.add hIntDivSq) hIntDn
    rw [hEq, hSub] at hI
    exact sub_nonneg.mp hI
  refine ⟨hIntDn,hIntCv,hIntDivSq,hLe,divergence_zero hU hKU v hv₁ hTan,?_⟩
  intro i
  let f : E4 → ℝ := innerSL ℝ (b i)
  let W : E4 → E4 := fun x => f x • v x
  have hW : ContDiffOn ℝ 1 W U := (innerSL ℝ (b i)).contDiff.contDiffOn.smul hv₁
  have hTrace : ∀ x ∈ S, inner ℝ (W x) x = 0 := by
    intro x hx
    simp only [W, real_inner_smul_left, hTan x hx, mul_zero]
  have hZero := divergence_zero hU hKU W hW hTrace
  have hCont : ContinuousOn (fun x => inner ℝ (v x) (b i)) U :=
    hv.continuousOn.inner continuousOn_const
  have hContF : ContinuousOn (fun x => inner ℝ x (b i)) U := continuousOn_id.inner continuousOn_const
  have hIntV : Integrable (fun x => inner ℝ (v x) (b i)) μ :=
    integrable_ball_of_continuousOn (hCont.mono hKU)
  have hIntF : Integrable (fun x => inner ℝ x (b i) * div v x) μ :=
    integrable_ball_of_continuousOn ((hContF.mul (continuous_divergence hU hv₁)).mono hKU)
  have hMean :
      (∫ x, divergence W x ∂μ) =
        ∫ x, inner ℝ (v x) (b i) + inner ℝ x (b i) * div v x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxU := hKU (Metric.ball_subset_closedBall hx)
    have hdx : DifferentiableAt ℝ v x := ((hv₁.differentiableOn (by decide)) x hxU).differentiableAt
      (hU.mem_nhds hxU)
    have h := divergence_smul (innerSL ℝ (b i)).differentiableAt hdx
    change divergence W x = _ at h
    rw [h, (innerSL ℝ (b i)).fderiv]
    change innerSL ℝ (b i) x * div v x + innerSL ℝ (b i) (v x) = _
    rw [← inner_column i x, ← inner_column i (v x), add_comm]
  rw [hMean, integral_add hIntV hIntF] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

run_cmd recordBoundary "UNIT_BALL_DIV_CURL_AND_MEAN_EXACT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroUnitBallFieldsSatisfyEuclideanDivCurlEnergy
