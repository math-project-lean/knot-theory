import KnotHolonomy.ProofExecution20261113.OriginalMeasuredSeparatorOverlapsHaveTheirSameExhaustedLimits
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorTransitionsHaveTheirActualFirstDerivative


universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (μ D)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (the_actual_compact_overlap_has_its_common_supported_cutoff)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (actualTransitionDerivative the_actual_compact_uniform_jet_returns_the_same_pointwise_derivative
   the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative)
open OriginalMeasuredSeparatorOverlapsHaveTheirSameExhaustedLimits
  (the_same_measured_separator_overlaps_have_their_exhausted_limits)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point)
open private smooth_direction compact_direction support_direction_subset
  memLp_supported_smul continuous_supported_smul weak_supported_product
  direction_zero_on_open_of_eq_const from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
open private mollifyBall mollifyBall_derivative mollifyBall_scaled_uniform dilRadius_pos from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
open private dilRadius dilRadius_bounds tendsto_dilRadius from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

private def D201StrongLocalSix {E : Type u} [NormedAddCommGroup E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) : Prop :=
  ∀ K : Set E4, IsCompact K → K ⊆ W →
    let μ := (volume : Measure E4).restrict K
    (∀ n, MemLp (f n) 6 μ) ∧ MemLp F 6 μ ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 μ) atTop (𝓝 0)

private def D201WeakLimitType : Prop :=
  ∀ (W : Set E4) (h D : ℕ → E4 → Matrix2) (H DL : E4 → Matrix2) (i : Fin 4),
    IsOpen W → D201StrongLocalSix W h H → D201StrongLocalSix W D DL →
    (∀ n, overlapWeakDerivative W (h n) (D n) i) →
    overlapWeakDerivative W H DL i

private theorem d201_continuous_test_bound {ψ : E4 → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖ψ x‖ ≤ M := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private theorem d201_restrict_test_integral {F₀ : Type u} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [CompleteSpace F₀] {C W : Set E4} {ψ : E4 → ℝ}
    (hCW : C ⊆ W) (hsupp : tsupport ψ ⊆ C) (f : E4 → F₀) :
    (∫ x, ψ x • f x ∂(volume.restrict W)) = ∫ x, ψ x • f x ∂(volume.restrict C) := by
  have integral_eq {S : Set E4} (hS : tsupport ψ ⊆ S) :
      (∫ x, ψ x • f x ∂(volume.restrict S)) = ∫ x, ψ x • f x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), zero_smul]
  exact (integral_eq (hsupp.trans hCW)).trans (integral_eq hsupp).symm

private theorem d201_strong_six_passes_supported_test {F₀ : Type u} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [CompleteSpace F₀] {C W : Set E4} {ψ : E4 → ℝ}
    {f : ℕ → E4 → F₀} {F : E4 → F₀}
    (hC : IsCompact C) (hCW : C ⊆ W) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ C)
    (hf : D201StrongLocalSix W f F) :
    Integrable (fun x => ‖ψ x • F x‖) (volume.restrict W) ∧
      Tendsto (fun n => ∫ x, ψ x • f n x ∂(volume.restrict W)) atTop
        (𝓝 (∫ x, ψ x • F x ∂(volume.restrict W))) := by
  let ν := (volume : Measure E4).restrict C
  let _ : IsFiniteMeasure ν := ⟨by simpa [ν] using hC.measure_lt_top (μ := volume)⟩
  obtain ⟨hMem, hF, hLim⟩ := hf C hC hCW
  change (∀ n, MemLp (f n) 6 ν) at hMem
  change MemLp F 6 ν at hF
  change Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 ν) atTop (𝓝 0) at hLim
  obtain ⟨M, hM, hψM⟩ := d201_continuous_test_bound hψ hψc
  have hIntegrable (g : E4 → F₀) (hg : MemLp g 6 ν) :
      Integrable (fun x => ψ x • g x) ν :=
    (hg.integrable (by norm_num)).bdd_smul M hψ.aestronglyMeasurable (Eventually.of_forall hψM)
  have hIntF := hIntegrable F hF
  constructor
  · have hOn : IntegrableOn (fun x => ‖ψ x • F x‖) C volume := hIntF.norm
    exact (hOn.integrable_of_forall_notMem_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)), zero_smul, norm_zero]).integrableOn
  · simp only [d201_restrict_test_integral hCW hsupp]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let B := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
    have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
    have hSmall : Tendsto (fun n => M * (eLpNorm (fun x => f n x - F x) 6 ν * B).toReal)
        atTop (𝓝 0) := by
      have hScaled := ENNReal.Tendsto.mul_const (b := B) hLim (Or.inr hB)
      rw [zero_mul] at hScaled
      have hReal := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hScaled
      simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using hReal.const_mul M
    refine tendsto_const_nhds.squeeze hSmall (fun _ => norm_nonneg _) fun n => ?_
    let g := fun x => f n x - F x
    have hg : MemLp g 6 ν := (hMem n).sub hF
    have hgInt : Integrable g ν := hg.integrable (by norm_num)
    have hProduct : eLpNorm g 6 ν * B ≠ ⊤ := ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne hB
    have hCompare : (eLpNorm g 1 ν).toReal ≤ (eLpNorm g 6 ν * B).toReal :=
      ENNReal.toReal_mono hProduct
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 6)
          hg.aestronglyMeasurable)
    have hNorm : (∫ x, ‖g x‖ ∂ν) = (eLpNorm g 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable]
    rw [← integral_sub (hIntegrable _ (hMem n)) hIntF]
    simp only [← smul_sub]
    calc
      ‖∫ x, ψ x • g x ∂ν‖ ≤ ∫ x, ‖ψ x • g x‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * ‖g x‖ ∂ν :=
        integral_mono (hIntegrable g hg).norm (hgInt.norm.const_mul M) fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _)
      _ = M * (eLpNorm g 1 ν).toReal := by rw [integral_const_mul, hNorm]
      _ ≤ M * (eLpNorm g 6 ν * B).toReal := mul_le_mul_of_nonneg_left hCompare hM

private theorem d201_weak_limit :
    D201WeakLimitType := by
  intro W h D H DL i _hW hSix dSix hRows φ hφ hφc hsupp
  have hDir : Continuous (direction φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDirC : HasCompactSupport (direction φ i) := hφc.fderiv_apply ℝ
    (S4StereographicMetric.basis i)
  have hDirSupp : tsupport (direction φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ
      (S4StereographicMetric.basis i)
  obtain ⟨hD, hDLim⟩ :=
    d201_strong_six_passes_supported_test hφc hsupp hφ.continuous hφc Subset.rfl dSix
  obtain ⟨hH, hHLim⟩ := d201_strong_six_passes_supported_test hφc hsupp hDir hDirC hDirSupp hSix
  refine ⟨hD, hH, tendsto_nhds_unique hDLim ?_⟩
  exact hHLim.neg.congr fun n => ((hRows n φ hφ hφc hsupp).2.2).symm

private theorem d201_continuous_compact_mem {F₀ : Type u} [NormedAddCommGroup F₀]
    {K : Set E4} {f : E4 → F₀}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    MemLp f 6 ((volume : Measure E4).restrict K) := by
  letI : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C ?_
  exact (ae_restrict_mem hK.measurableSet).mono hC

private theorem d201_weak_restrict {O W : Set E4} {f g : E4 → Matrix2} {i : Fin 4}
    (hOW : O ⊆ W) (hw : overlapWeakDerivative W f g i) :
    weakSixLocalDirection O f g i := by
  intro φ hφ hφc hφO
  have hDirSupp : tsupport (direction φ i) ⊆ O :=
    (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans hφO
  have hEq := (hw φ hφ hφc (hφO.trans hOW)).2.2
  rw [d201_restrict_test_integral hOW hφO g, d201_restrict_test_integral hOW hDirSupp f] at hEq
  exact hEq

-- First-order part of the supported-jet approximation: there is no second-order input.
private theorem d201_first_approx {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (O K : Set E4) (f : E4 → E) (g : Fin 4 → E4 → E)
    (hO : IsOpen O) (hOB : O ⊆ Ball) (hK : IsCompact K) (hKO : K ⊆ O)
    (hfC : ContinuousOn f O) (hgC : ∀ i, ContinuousOn (g i) O)
    (hf : MemLp f 6 ((volume : Measure E4).restrict O))
    (hg : ∀ i, MemLp (g i) 6 ((volume : Measure E4).restrict O) ∧
      weakSixLocalDirection O f (g i) i) :
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ 1 (F n)) ∧ TendstoUniformlyOn F f atTop K ∧
      ∀ i, TendstoUniformlyOn (fun n => D (F n) i) (g i) atTop K := by
  obtain ⟨χ, V, hV, hKV, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let a : E4 → E := fun x => χ x • f x
  let b : Fin 4 → E4 → E := fun i x => D χ i x • f x + χ x • g i x
  have hA : MemLp a 6 μ := memLp_supported_smul hO hχ.continuous hχc hχO hf
  have hB : ∀ i, MemLp (b i) 6 μ ∧ weakSixDirection a (b i) i := by
    intro i
    refine ⟨?_, weak_supported_product hOB hχ hχc hχO hf (hg i).1 (hg i).2⟩
    exact (memLp_supported_smul hO (smooth_direction hχ i).continuous
      (compact_direction hχc i) ((support_direction_subset χ i).trans hχO) hf).add
      (memLp_supported_smul hO hχ.continuous hχc hχO (hg i).1)
  have hAc : Continuous a := continuous_supported_smul hO hχ.continuous hχO hfC
  have hBc (i : Fin 4) : Continuous (b i) :=
    (continuous_supported_smul hO (smooth_direction hχ i).continuous
      ((support_direction_subset χ i).trans hχO) hfC).add
      (continuous_supported_smul hO hχ.continuous hχO (hgC i))
  have hKB := hKO.trans hOB
  have hDA (i : Fin 4) := direction_zero_on_open_of_eq_const hV hOne i
  have ha : EqOn a f K := fun x hx => by simp [a, hOne x (hKV hx)]
  have hb (i : Fin 4) : EqOn (b i) (g i) K := fun x hx => by
    simp [b, hOne x (hKV hx), hDA i x (hKV hx)]
  let F : ℕ → E4 → E := mollifyBall a
  have hF (n : ℕ) := mollifyBall_derivative a b hA hB n
  have hFa : TendstoUniformlyOn F a atTop K := by
    simpa only [F, one_smul] using
      (mollifyBall_scaled_uniform a hA hAc.continuousOn (fun _ => 1) tendsto_const_nhds
        (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB).1
  refine ⟨F, fun n => (hF n).1.of_le (by simp), hFa.congr_right ha, ?_⟩
  intro i
  have hBi := (mollifyBall_scaled_uniform (b i) (hB i).1 (hBc i).continuousOn
      dilRadius tendsto_dilRadius (fun n => ⟨(dilRadius_pos n).le,
        (dilRadius_bounds n).2.1.le⟩) hK hKB).1
  refine (hBi.congr (Eventually.of_forall fun n y hy => ?_)).congr_right (hb i)
  exact ((hF n).2.2 y (hKB hy) i).symm

private theorem d201_classical (W : Set E4) (H : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2)
    (hW : IsOpen W) (hWB : W ⊆ Ball) (hH : ContinuousOn H W)
    (hP : ∀ i, ContinuousOn (P i) W) (hWeak : ∀ i, overlapWeakDerivative W H (P i) i) :
    (∀ x ∈ W, HasFDerivAt H (actualTransitionDerivative (fun i => P i x)) x) ∧
    (∀ i x, x ∈ W → fderiv ℝ H x (S4StereographicMetric.basis i) = P i x) ∧
    ContDiffOn ℝ 1 H W := by
  have hLocal (x : E4) (hx : x ∈ W) :
      HasFDerivAt H (actualTransitionDerivative (fun i => P i x)) x ∧ ContDiffAt ℝ 1 H x := by
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx)
    let C := Metric.closedBall x (r / 2)
    let O := Metric.ball x (r / 2)
    let K := Metric.closedBall x (r / 4)
    let V := Metric.ball x (r / 4)
    have hCW : C ⊆ W := (Metric.closedBall_subset_ball (by linarith)).trans hrW
    have hOC : O ⊆ C := Metric.ball_subset_closedBall
    have hOW : O ⊆ W := hOC.trans hCW
    have hKO : K ⊆ O := Metric.closedBall_subset_ball (by linarith)
    have hVK : V ⊆ K := Metric.ball_subset_closedBall
    have hxV : x ∈ V := Metric.mem_ball_self (by positivity)
    have hμ : (volume : Measure E4).restrict O ≤ volume.restrict C :=
      Measure.restrict_mono hOC le_rfl
    have hf := (d201_continuous_compact_mem (isCompact_closedBall x (r/2)) (hH.mono hCW)).mono_measure hμ
    have hg (i : Fin 4) :=
      (d201_continuous_compact_mem (isCompact_closedBall x (r/2)) ((hP i).mono hCW)).mono_measure hμ
    obtain ⟨F, hF, hVal, hRows⟩ := d201_first_approx O K H P
      Metric.isOpen_ball (hOW.trans hWB) (isCompact_closedBall _ _) hKO (hH.mono hOW)
      (fun i => (hP i).mono hOW) hf (fun i => ⟨hg i, d201_weak_restrict hOW (hWeak i)⟩)
    have hJet := the_actual_compact_uniform_jet_returns_the_same_pointwise_derivative
      V K F H P Metric.isOpen_ball hVK hF hVal hRows
    exact ⟨hJet.1 x hxV, hJet.2.2.contDiffAt (Metric.isOpen_ball.mem_nhds hxV)⟩
  refine ⟨fun x hx => (hLocal x hx).1, ?_, fun x hx => (hLocal x hx).2.contDiffWithinAt⟩
  intro i x hx
  rw [(hLocal x hx).1.fderiv]
  exact the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative.1 _ _

local instance d201_endomorphismNorm : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Matrix2) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

local instance d201_endomorphismNormedSpace : NormedSpace ℝ (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedSpace (E := Matrix2) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

private def d201_multiplication : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  (LinearMap.mul ℝ Matrix2).toContinuousBilinearMap

private theorem d201_product_row {H G : E4 → Matrix2} {x : E4}
    (hH : DifferentiableAt ℝ H x) (hG : DifferentiableAt ℝ G x) (k : Fin 4) :
    D (fun y => H y * G y) k x = D H k x * G x + H x * D G k x := by
  have hL : HasFDerivAt (fun y => d201_multiplication (H y))
      (d201_multiplication.comp (fderiv ℝ H x)) x :=
    d201_multiplication.hasFDerivAt.comp x hH.hasFDerivAt
  have hD := (hL.clm_apply hG.hasFDerivAt).fderiv
  calc
    _ = H x * D G k x + D H k x * G x := congrArg
      (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis k)) hD
    _ = _ := add_comm _ _


theorem the_same_exhausted_separator_transitions_have_their_actual_first_derivative :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ)
    (ι tail τ : ℕ → ℕ)
    (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (δ E Q C₃ C₆ C_sec M : ℝ),
    let I := ↥(centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    let U := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
    let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
    let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
    let k := ι ∘ tail ∘ τ
    let center := fun n (c : I) => Y (tail (τ n)) + s (tail (τ n)) • c.val
    let scale := fun n (c : I) => s (tail (τ n)) * radius c.val
    let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => center n c + scale n c • x
    let T := fun (c d : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
    let W := fun c d => U ∩ T c d ⁻¹' U
    let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let eChart := fun n c x => (scale n c)^4 * e (k n) (ψ n c x)
    (∀ c : I, 0 < radius c.val) → (∀ n, 0 < s n) →
    StrictMono tail → StrictMono τ →
    0 ≤ δ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
    ∀ (d : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (aGauge : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (g : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (a : I → ℕ → Fin 4 → X) (a₄ : I → ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ)
      (f : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
      (v : I → ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
      (vLim : I → Fin m → Fin 4 → (Kchart →ᵇ ℝ)),
    let aRead := fun c n i x => ((a c (τ n) i).val.1 x)
    let jRead := fun c n j i x => ((a c (τ n) i).val.2 j x)
    let Fg := fun c n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aRead c n i x) (fun j i => jRead c n j i x)
    (∀ c n, ‖a₄ c (τ n)‖ ≤ δ ∧
      KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 b (a c (τ n)) (a₄ c (τ n)) (d c (τ n)) E 8 Q C₃ C₆ C_sec M) →
    (∀ c n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (g c (τ n)) ∧
      (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (g c (τ n)).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i,
      (g c (τ n)).2.1 i x =
        (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (scale n c • A (k n) i (ψ n c x)) -
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aRead c n i x) * (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n z i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
      v c n z i ⟨x,hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead b z (aRead c n i x)) →
    (∀ c z i, Tendsto (fun n => v c n z i) atTop (𝓝 (vLim c z i))) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
      Fg c n x i j =
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge c (τ n) x) ((scale n c)^2 • F₀ (k n) (ψ n c x) i j)) →
    (∀ c n, f c (τ n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart n c) →
    (∀ c n, Integrable (eChart n c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) →
    let rel := fun n c d x => aGauge c (τ n) x * (aGauge d (τ n) (T c d x))⁻¹
    let h := fun n c d => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T c d)
    let aR := fun c d n i x => (radius c.val / radius d.val) • aRead d n i (T c d x)
    let jR := fun c d n j i x => (radius c.val / radius d.val)^2 • jRead d n j i (T c d x)
    (StrictMono ι → StrictMono k) ∧
    (∀ n c d x, ψ n d (T c d x) = ψ n c x ∧ scale n c / scale n d = radius c.val / radius d.val) ∧
    (∀ c d, IsOpen (W c d) ∧ T c d '' W c d = W d c) ∧
    (∀ n c x, T c c x = x ∧ h n c c x = 1) ∧
    (∀ n c d l x, T d l (T c d x) = T c l x ∧ h n c d x * h n d l (T c d x) = h n c l x) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)), ∀ i j,
      Fg c n x i j = (radius c.val / radius d.val)^2 • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (rel n c d x) (Fg d n (T c d x) i j)) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)),
      f c (τ n) x = (radius c.val / radius d.val)^4 * f d (τ n) (T c d x)) ∧
    (∀ n c d B, MeasurableSet B → B ⊆ W c d →
      (∫ x in B, f c (τ n) x) = ∫ x in T c d '' B, f d (τ n) x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n c d,
      let ν : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict (W c d)
      KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeW26 (W c d) (h n c d) (aRead c n) (aR c d n) (jRead c n) (jR c d n) ∧
      (eLpNorm (h n c d) 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow (h n c d) (aRead c n) (aR c d n) i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeSecondRow (h n c d) (aRead c n) (aR c d n)
        (jRead c n) (jR c d n) j i) 6 ν).toReal ≤ C) ∧
    ∀ (σ₀ : ℕ → ℕ), StrictMono σ₀ →
      let Wp := fun cd : I × I => W cd.1 cd.2
      let hp := fun (cd : I × I) n => h n cd.1 cd.2
      let Dp := fun (cd : I × I) n => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow
        (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      ∃ (r : ℕ → ℕ) (Kex : (I × I) → ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (L : (cd : I × I) → (n : ℕ) → KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence.OverlapWindowLimit (Kex cd n))
        (H : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (D : (I × I) → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (G : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
        let q := σ₀ ∘ r
        StrictMono r ∧ StrictMono q ∧ StrictMono (τ ∘ q) ∧
        (StrictMono ι → StrictMono (k ∘ q)) ∧
        (∀ cd, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.IsActualOverlapCompactExhaustion (Wp cd) (Kex cd)) ∧
        KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.ExhaustedOverlapRowsOf Wp Kex
          (fun cd => hp cd ∘ q) (fun cd => Dp cd ∘ q) L H D ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd → ∃ j, K ⊆ interior (Kex cd j)) ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd →
          let νK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict K
          Tendsto (fun n => eLpNorm (fun x => hp cd (q n) x - H cd x) 6 νK) atTop (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun x => Dp cd (q n) i x - D cd i x) 6 νK) atTop (𝓝 0)) ∧
        (∀ cd x, x ∈ Wp cd → ((G cd x : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = H cd x) ∧
        (∀ cd, ContinuousOn (G cd) (Wp cd)) ∧
        (∀ c x, x ∈ W c c → G (c,c) x = 1) ∧
        (∀ c d l x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          G (c,d) x * G (d,l) (T c d x) = G (c,l) x) ∧
        (∀ c d x, x ∈ W c d → G (d,c) (T c d x) = (G (c,d) x)⁻¹) ∧
        (∀ n c d B, MeasurableSet B → B ⊆ W c d →
          (∫ x in B, f c (τ (q n)) x) = ∫ x in T c d '' B, f d (τ (q n)) x) ∧
        (∀ c d i, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapWeakDerivative (W c d) (H (c,d)) (D (c,d) i) i) ∧
        (∀ c d, ContDiffOn ℝ 1 (H (c,d)) (W c d)) ∧
        (∀ c d x, x ∈ W c d →
          HasFDerivAt (H (c,d)) (KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows.actualTransitionDerivative (fun i => D (c,d) i x)) x) ∧
        (∀ c d i x, x ∈ W c d → fderiv ℝ (H (c,d)) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis i) = D (c,d) i x) ∧
        (∀ c i x, x ∈ W c c → D (c,c) i x = 0) ∧
        (∀ c d l i x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          D (c,d) i x * H (d,l) (T c d x) +
            (radius c.val / radius d.val) • (H (c,d) x * D (d,l) i (T c d x)) =
              D (c,l) i x) := by
  classical
  intro centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
    I U Kchart μK k center scale ψ T W F₀ eChart
    hRadius hs hTail hτ hδ hQ hC₃ hC₆
    dm aGauge g a a₄ f v vLim aRead jRead Fg
    hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable rel h aR jR
  obtain ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, hLater⟩ :=
    the_same_measured_separator_overlaps_have_their_exhausted_limits
      centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
      hRadius hs hTail hτ hδ hQ hC₃ hC₆ dm aGauge g a a₄ f v vLim
      hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable
  refine ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, ?_⟩
  intro σ₀ hσ₀ Wp hp Dp
  obtain ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ⟩ := hLater σ₀ hσ₀
  let q := σ₀ ∘ r
  refine ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, ?_⟩
  obtain ⟨C, hC, hBounds⟩ := hBound
  have hStrongH (c d : I) :
      D201StrongLocalSix (W c d) (fun n => hp (c,d) (q n)) (H (c,d)) := by
    intro K hK hKW
    let νK := (volume : Measure E4).restrict K
    have hμ : νK ≤ (volume : Measure E4).restrict (W c d) := Measure.restrict_mono hKW le_rfl
    exact ⟨fun n => ((hBounds (q n) c d).1.1).mono_measure hμ,
      d201_continuous_compact_mem hK ((hRows.2.1 (c,d)).mono hKW),
      (hStrong (c,d) K hK hKW).1⟩
  have hStrongP (c d : I) (i : Fin 4) :
      D201StrongLocalSix (W c d) (fun n => Dp (c,d) (q n) i) (D₀ (c,d) i) := by
    intro K hK hKW
    let νK := (volume : Measure E4).restrict K
    have hμ : νK ≤ (volume : Measure E4).restrict (W c d) := Measure.restrict_mono hKW le_rfl
    exact ⟨fun n => (((hBounds (q n) c d).1.2.1 i).1).mono_measure hμ,
      d201_continuous_compact_mem hK ((hRows.2.2.1 (c,d) i).mono hKW),
      (hStrong (c,d) K hK hKW).2 i⟩
  have hWeak (c d : I) (i : Fin 4) : overlapWeakDerivative (W c d) (H (c,d)) (D₀ (c,d) i) i :=
    d201_weak_limit (W c d) (fun n => hp (c,d) (q n)) (fun n => Dp (c,d) (q n) i)
      (H (c,d)) (D₀ (c,d) i) i (hGeom c d).1 (hStrongH c d) (hStrongP c d i)
      (fun n => ((hBounds (q n) c d).1.2.1 i).2)
  have hWB (c d : I) : W c d ⊆ Ball :=
    (show W c d ⊆ U from Set.inter_subset_left).trans
      (show U ⊆ Ball from Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hJet (c d : I) := d201_classical (W c d) (H (c,d)) (D₀ (c,d))
    (hGeom c d).1 (hWB c d) (hRows.2.1 (c,d)) (hRows.2.2.1 (c,d)) (hWeak c d)
  have hRead (c d : I) (i : Fin 4) (x : E4) (hx : x ∈ W c d) :
      fderiv ℝ (H (c,d)) x (S4StereographicMetric.basis i) = D₀ (c,d) i x :=
    (hJet c d).2.1 i x hx
  refine ⟨hWeak, fun c d => (hJet c d).2.2, fun c d => (hJet c d).1, hRead, ?_, ?_⟩
  · intro c i x hx
    have hOne : H (c,c) =ᶠ[𝓝 x] (fun _ => (1 : Matrix2)) := by
      have hWN : W c c ∈ 𝓝 x := (hGeom c c).1.mem_nhds hx
      filter_upwards [hWN] with y hy
      change H (c,c) y = 1
      rw [← hG (c,c) y hy, hGOne c y hy] <;> rfl
    rw [← hRead c c i x hx, hOne.fderiv_eq]
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply]
  · intro c d l i x hx hy hz
    have hTD (c d : I) (y : E4) : DifferentiableAt ℝ (T c d) y := by
      change DifferentiableAt ℝ (fun z : E4 => (radius d.val)⁻¹ • (c.val + radius c.val • z - d.val)) y
      fun_prop
    have hTC (c d : I) : Continuous (T c d) :=
      (show Differentiable ℝ (T c d) from fun y => hTD c d y).continuous
    have hTder :
        fderiv ℝ (T c d) x = (radius c.val / radius d.val) • ContinuousLinearMap.id ℝ E4 :=
      (the_actual_affine_charts_identify_their_common_point c.val d.val (radius c.val)
        (radius d.val) (hRadius c) (hRadius d)).2.2.2.2 x
    let O := (W c d ∩ (T c d) ⁻¹' W d l) ∩ W c l
    have hO : IsOpen O := ((hGeom c d).1.inter ((hGeom d l).1.preimage (hTC c d))).inter (hGeom c l).1
    have hxO : x ∈ O := ⟨⟨hx, hy⟩, hz⟩
    have hLocal : (fun y => H (c,d) y * H (d,l) (T c d y)) =ᶠ[𝓝 x] H (c,l) := by
      filter_upwards [hO.mem_nhds hxO] with y hh
      have hcdy : y ∈ W c d := hh.1.1
      have hdly : T c d y ∈ W d l := hh.1.2
      have hcly : y ∈ W c l := hh.2
      have hEq := congrArg (fun u : SU2 => (u : Matrix2)) (hGTriple c d l y hcdy hdly hcly)
      change (G (c,d) y : Matrix2) * (G (d,l) (T c d y) : Matrix2) = (G (c,l) y : Matrix2) at hEq
      rw [hG (c,d) y hcdy, hG (d,l) (T c d y) hdly, hG (c,l) y hcly] at hEq
      exact hEq
    have hLeft : DifferentiableAt ℝ (H (c,d)) x := ((hJet c d).1 x hx).differentiableAt
    let L : E4 →L[ℝ] Matrix2 := actualTransitionDerivative (fun j => D₀ (d,l) j (T c d x))
    let Lₜ : E4 →L[ℝ] E4 := fderiv ℝ (T c d) x
    have hChain : HasFDerivAt (fun y : E4 => H (d,l) (T c d y)) (L.comp Lₜ) x :=
      ((hJet d l).1 (T c d x) hy).comp x (hTD c d x).hasFDerivAt
    have hChainRow :
        fderiv ℝ (fun y => H (d,l) (T c d y)) x (S4StereographicMetric.basis i) =
          (radius c.val / radius d.val) • D₀ (d,l) i (T c d x) := by
      let eᵢ : E4 := S4StereographicMetric.basis i
      have hLₜ : Lₜ eᵢ = (radius c.val / radius d.val) • eᵢ :=
        congrArg (fun F : E4 →L[ℝ] E4 => F eᵢ) hTder
      have hL : L eᵢ = D₀ (d,l) i (T c d x) :=
        the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative.1 _ _
      calc
        _ = L (Lₜ eᵢ) := congrArg (fun F : E4 →L[ℝ] Matrix2 => F eᵢ) hChain.fderiv
        _ = L ((radius c.val / radius d.val) • eᵢ) := congrArg L hLₜ
        _ = _ := by rw [map_smul, hL]
    have hProduct := d201_product_row hLeft hChain.differentiableAt i
    change fderiv ℝ (fun y => H (c,d) y * H (d,l) (T c d y)) x (S4StereographicMetric.basis i) =
      fderiv ℝ (H (c,d)) x (S4StereographicMetric.basis i) * H (d,l) (T c d x) +
        H (c,d) x * fderiv ℝ (fun y => H (d,l) (T c d y)) x (S4StereographicMetric.basis i)
      at hProduct
    rw [hLocal.fderiv_eq, hRead c l i x hz, hRead c d i x hx, hChainRow, Matrix.mul_smul] at hProduct
    exact hProduct.symm

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorTransitionsHaveTheirActualFirstDerivative
