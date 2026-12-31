import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroUnitBallFieldsSatisfyEuclideanDivCurlEnergy
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarMeanSatisfiesSobolevPoincare

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroUnitBallFieldsHaveFullH1Control

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B948:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3ae050c5cdf4_B948_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B948" then
    IO.FS.withFile "B948_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem integral_sq_from_centered {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (m : ℝ)
    (hf : Integrable f μ) (hC : Integrable (fun x => (f x - m) ^ 2) μ)
    (hZero : (∫ x, (f x - m) ∂μ) = 0) :
    Integrable (fun x => (f x) ^ 2) μ ∧
      (∫ x, (f x) ^ 2 ∂μ) = (∫ x, (f x - m) ^ 2 ∂μ) + (μ Set.univ).toReal * m ^ 2 := by
  have hLin : Integrable (fun x => 2 * m * (f x - m)) μ :=
    (hf.sub (integrable_const m)).const_mul (2 * m)
  have hSum : Integrable (fun x => (f x - m) ^ 2 + 2 * m * (f x - m)) μ := hC.add hLin
  have hConst : Integrable (fun _ : X => m ^ 2) μ := integrable_const _
  have hExp (x : X) : (f x) ^ 2 = (f x - m) ^ 2 + 2 * m * (f x - m) + m ^ 2 := by ring
  simp_rw [hExp]
  refine ⟨hSum.add hConst, ?_⟩
  rw [integral_add hSum hConst, integral_add hC hLin, integral_const_mul, hZero]
  simp only [mul_zero, add_zero, integral_const, smul_eq_mul, measureReal_def]

private theorem square_mean_le_integral_sq {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g q : X → ℝ) (m : ℝ)
    (hg : Integrable (fun x => (g x) ^ 2) μ)
    (hq : Integrable (fun x => (q x) ^ 2) μ)
    (hProd : Integrable (fun x => q x * g x) μ)
    (hCap : ∀ᵐ x ∂μ, (q x) ^ 2 ≤ 1)
    (hMean : (∫ x, q x * g x ∂μ) = -((μ Set.univ).toReal * m)) :
    (μ Set.univ).toReal * m ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
  have hBound : (∫ x, (q x) ^ 2 ∂μ) ≤ (μ Set.univ).toReal := by
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def] using
      integral_mono_ae hq (integrable_const (1 : ℝ)) hCap
  have hLin := hProd.const_mul (2 * m)
  have hSum : Integrable (fun x => (g x) ^ 2 + 2 * m * (q x * g x)) μ := hg.add hLin
  have hQuad := hq.const_mul (m ^ 2)
  have hExp (x : X) : (g x + m * q x) ^ 2 =
      (g x) ^ 2 + (2 * m) * (q x * g x) + m ^ 2 * (q x) ^ 2 := by ring
  have hNonneg : 0 ≤ ∫ x, (g x + m * q x) ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [hExp] at hNonneg
  rw [integral_add hSum hQuad, integral_add hg hLin, integral_const_mul,
    integral_const_mul, hMean] at hNonneg
  have hQuadBound := mul_le_mul_of_nonneg_left hBound (sq_nonneg m)
  nlinarith only [hNonneg, hQuadBound]

run_cmd recordBoundary "FINITE_MEASURE_VARIANCE_AND_MOMENT_INEQUALITIES"

theorem the_same_original_normal_zero_field_has_full_H1_div_curl_control :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let K := Metric.closedBall (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let div := fun (v : E4 → E4) (x : E4) =>
    ∑ i : Fin 4, inner ℝ (fderiv ℝ v x (b i)) (b i);
  let grad := fun (v : E4 → E4) (x : E4) (j i : Fin 4) =>
    inner ℝ (fderiv ℝ v x (b j)) (b i);
  ∀ U : Set E4, IsOpen U → K ⊆ U →
    ∀ v : E4 → E4, ContDiffOn ℝ 2 v U →
      (∀ x ∈ S, inner ℝ (v x) x = 0) →
      let dn := fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, (grad v x j i)^2;
      let cv := fun x : E4 => (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4,
        (grad v x j i - grad v x i j)^2;
      Integrable (fun x : E4 => ‖v x‖ ^ 2 + dn x) μ ∧
      Integrable (fun x : E4 => cv x + (div v x)^2) μ ∧
      (∫ x : E4, ‖v x‖ ^ 2 + dn x ∂μ) ≤ (70 : ℝ) * ∫ x : E4, cv x + (div v x)^2 ∂μ := by
  intro E4 B K S μ b div grad U hU hKU v hv hNormal dn cv
  obtain ⟨hMassPos, hMassFinite, hScalar⟩ :=
    OriginalUnitBallScalarMeanSatisfiesSobolevPoincare.the_actual_unit_ball_mean_controls_the_same_scalar_by_its_gradient
  let _ : IsFiniteMeasure μ := ⟨hMassFinite⟩
  obtain ⟨hIntDn, hIntCv, hIntDiv, hDn, _, hMean⟩ :=
    (OriginalNormalZeroUnitBallFieldsSatisfyEuclideanDivCurlEnergy.the_same_original_normal_zero_field_controls_its_full_gradient_by_div_curl
      U hU hKU).2 v hv hNormal
  let V := (μ Set.univ).toReal
  let f (i : Fin 4) (x : E4) := inner ℝ (v x) (b i)
  let q (i : Fin 4) (x : E4) := inner ℝ x (b i)
  let m (i : Fin 4) : ℝ := (∫ x, f i x ∂μ) / V
  let ed (i : Fin 4) (x : E4) := ∑ j : Fin 4, (grad v x j i) ^ 2
  have hv₁ : ContDiffOn ℝ 1 v U := hv.of_le (by decide)
  have hDerivative : ContinuousOn (fderiv ℝ v) U :=
    hv.continuousOn_fderiv_of_isOpen hU (by decide)
  have hFC (i : Fin 4) : f i = (innerSL ℝ (b i)) ∘ v :=
    funext (fun x => real_inner_comm (b i) (v x))
  have hCoordSmooth (i : Fin 4) : ContDiffOn ℝ 1 (f i) U := by
    rw [hFC i]
    exact (innerSL ℝ (b i)).contDiff.comp_contDiffOn hv₁
  have hCoordDeriv (i j : Fin 4) {x : E4} (hx : x ∈ U) :
      fderiv ℝ (f i) x (b j) = grad v x j i := by
    have hAt : DifferentiableAt ℝ v x :=
      (hv₁.differentiableOn (by decide) x hx).differentiableAt (hU.mem_nhds hx)
    rw [hFC i, ((innerSL ℝ (b i)).hasFDerivAt.comp x hAt.hasFDerivAt).fderiv]
    exact real_inner_comm (fderiv ℝ v x (b j)) (b i)
  have hOnBall {g : E4 → ℝ} (hg : ContinuousOn g U) : Integrable g μ :=
    ((hg.mono hKU).integrableOn_compact (isCompact_closedBall (0 : E4) 1)).mono_set
      Metric.ball_subset_closedBall
  have hBall : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hDivCont : ContinuousOn (div v) U :=
    continuousOn_finsetSum Finset.univ (fun j _ =>
      (hDerivative.clm_apply continuousOn_const).inner continuousOn_const)
  have hQCont (i : Fin 4) : Continuous (q i) :=
    continuous_id.inner continuous_const
  have hIntEd (i : Fin 4) : Integrable (ed i) μ :=
    hOnBall (continuousOn_finsetSum Finset.univ (fun j _ =>
      ((hDerivative.clm_apply continuousOn_const).inner continuousOn_const).pow 2))
  run_tac liftM (recordBoundary "ACTUAL_DIV_CURL_AND_SCALAR_MEAN_COORDINATE_DERIVATIVES")
  have hCoord (i : Fin 4) :
      Integrable (fun x => (f i x) ^ 2) μ ∧
        (∫ x, (f i x) ^ 2 ∂μ) ≤ 64 * (∫ x, ed i x ∂μ) + ∫ x, (div v x) ^ 2 ∂μ := by
    obtain ⟨hFInt, hVarianceInt, _, hZero, hVariance⟩ :=
      hScalar U hU hKU (f i) (hCoordSmooth i)
    have hDerivEq :
        (∫ x, ∑ j : Fin 4, (fderiv ℝ (f i) x (b j)) ^ 2 ∂μ) = ∫ x, ed i x ∂μ :=
      integral_congr_ae (hBall.mono (fun x hx => by
        dsimp [ed]
        exact Finset.sum_congr rfl (fun j _ =>
          congrArg (fun a : ℝ => a ^ 2) (hCoordDeriv i j (hKU (Metric.ball_subset_closedBall hx))))))
    rw [hDerivEq] at hVariance
    have hAbsQ : ∀ᵐ x ∂μ, (q i x) ^ 2 ≤ 1 := hBall.mono (fun x hx => by
      have hxNorm : ‖x‖ < 1 := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hx
      have hb : ‖b i‖ = 1 := by
        simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
          (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one i
      have hAbs : |q i x| ≤ ‖x‖ := by
        simpa only [q, hb, mul_one] using abs_real_inner_le_norm x (b i)
      calc
        (q i x) ^ 2 = |q i x| ^ 2 := (sq_abs _).symm
        _ ≤ 1 := by nlinarith [abs_nonneg (q i x)])
    have hMulMean : (∫ x, q i x * div v x ∂μ) = -(V * m i) := by
      have hMultiply : V * m i = ∫ x, f i x ∂μ := by
        have hV : V ≠ 0 := ne_of_gt hMassPos
        exact (mul_div_assoc _ _ _).symm.trans (mul_div_cancel_left₀ _ hV)
      rw [hMultiply]
      exact (neg_eq_iff_eq_neg.mpr (hMean i)).symm
    have hM := square_mean_le_integral_sq μ (div v) (q i) (m i)
      hIntDiv (hOnBall ((hQCont i).continuousOn.pow 2))
      (hOnBall ((hQCont i).continuousOn.mul hDivCont)) hAbsQ hMulMean
    obtain ⟨hF2Int, hDecomp⟩ := integral_sq_from_centered μ (f i) (m i) hFInt hVarianceInt hZero
    refine ⟨hF2Int, ?_⟩
    rw [hDecomp]
    exact add_le_add hVariance hM
  run_tac liftM (recordBoundary "ORIGINAL_COMPONENT_MEANS_AND_VARIANCE_CONTROL")
  have hPointNorm (x : E4) : (∑ i : Fin 4, (f i x) ^ 2) = ‖v x‖ ^ 2 := by
    simpa only [f, EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_sq_inner_left (v x)
  have hNormInt : Integrable (fun x => ‖v x‖ ^ 2) μ := by
    simp_rw [← hPointNorm]
    exact integrable_finsetSum Finset.univ (fun i _ => (hCoord i).1)
  have hSumEd : (∑ i : Fin 4, ∫ x, ed i x ∂μ) = ∫ x, dn x ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hIntEd i)]
    exact integral_congr_ae (Eventually.of_forall (fun _ => Finset.sum_comm))
  have hNorm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤
      64 * (∫ x, dn x ∂μ) + 4 * ∫ x, (div v x) ^ 2 ∂μ := by
    calc
      _ = ∑ i : Fin 4, ∫ x, (f i x) ^ 2 ∂μ := by
        rw [← integral_finsetSum Finset.univ (fun i _ => (hCoord i).1)]
        exact integral_congr_ae (Eventually.of_forall (fun x => (hPointNorm x).symm))
      _ ≤ ∑ i : Fin 4, (64 * (∫ x, ed i x ∂μ) + ∫ x, (div v x) ^ 2 ∂μ) :=
        Finset.sum_le_sum (fun i _ => (hCoord i).2)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumEd, Finset.sum_const]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  let rhs : ℝ := ∫ x, cv x + (div v x) ^ 2 ∂μ
  have hCurlNonneg : 0 ≤ ∫ x, cv x ∂μ := by
    apply integral_nonneg
    intro x
    dsimp [cv]
    positivity
  have hDivLe : (∫ x, (div v x) ^ 2 ∂μ) ≤ rhs := by
    rw [show rhs = (∫ x, cv x ∂μ) + ∫ x, (div v x) ^ 2 ∂μ from integral_add hIntCv hIntDiv]
    linarith
  have hRhsNonneg : 0 ≤ rhs := (integral_nonneg (fun _ => sq_nonneg _)).trans hDivLe
  refine ⟨hNormInt.add hIntDn, hIntCv.add hIntDiv, ?_⟩
  rw [integral_add hNormInt hIntDn]
  change _ ≤ 70 * rhs
  change (∫ x, dn x ∂μ) ≤ rhs at hDn
  linarith only [hNorm, hDivLe, hDn, hRhsNonneg]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroUnitBallFieldsHaveFullH1Control
