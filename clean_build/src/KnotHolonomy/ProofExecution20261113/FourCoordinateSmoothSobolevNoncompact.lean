import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal NNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevNoncompact

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B364:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_49a555b41e0f_B364_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B364" then
    IO.FS.withFile "B364_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume

private abbrev fixedBump : ContDiffBump (0 : E4) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private abbrev radius (n : ℕ) : ℝ := (n : ℝ) + 1
private abbrev scale (n : ℕ) : ℝ := (radius n)⁻¹
private abbrev cut (n : ℕ) (x : E4) : ℝ := fixedBump (scale n • x)
private abbrev cutProduct (g : E4 → ℝ) (n : ℕ) (x : E4) : ℝ := cut n x * g x

private abbrev D (g : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ g x (basis i)

private theorem radius_positive (n : ℕ) : 0 < radius n := by
  change 0 < (n : ℝ) + 1
  positivity

private theorem scale_positive (n : ℕ) : 0 < scale n :=
  inv_pos.mpr (radius_positive n)

private theorem cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) :=
  fixedBump.contDiff.comp (contDiff_id.const_smul (scale n))

private theorem cutProduct_smooth {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (cutProduct g n) :=
  (cut_smooth n).mul hg

private theorem cutProduct_compact (g : E4 → ℝ) (n : ℕ) :
    HasCompactSupport (cutProduct g n) := by
  have hCut : HasCompactSupport (cut n) :=
    fixedBump.hasCompactSupport.comp_smul (scale_positive n).ne'
  exact hCut.mul_right

private theorem cutProduct_tendsto (g : E4 → ℝ) (x : E4) :
    Tendsto (fun n : ℕ => cutProduct g n x) atTop (𝓝 (g x)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hCast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNorm : ‖x‖ < radius n := by
    change ‖x‖ < (n : ℝ) + 1
    linarith
  have hScaled : ‖scale n • x‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_positive n)]
    change (radius n)⁻¹ * ‖x‖ < 1
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ (radius_positive n)).mpr (by simpa only [one_mul] using hNorm)
  have hMem : scale n • x ∈ Metric.ball (0 : E4) fixedBump.rIn := by
    simpa only [fixedBump, Metric.mem_ball, dist_zero_right] using hScaled
  have hAt : cut n x = 1 :=
    Filter.EventuallyEq.eq_of_nhds (fixedBump.eventuallyEq_one_of_mem_ball hMem)
  change g x = cut n x * g x
  rw [hAt, one_mul]

private theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRadius : Tendsto radius atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) from zero_le_one)) hCast
  exact tendsto_inv_atTop_zero.comp hRadius

private theorem cut_fderiv (n : ℕ) (x : E4) :
    fderiv ℝ (cut n) x = scale n • fderiv ℝ (fixedBump : E4 → ℝ) (scale n • x) := by
  have hMap : HasFDerivAt (fun y : E4 => scale n • y)
      (scale n • ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).const_smul (scale n)
  have hSmooth : ContDiff ℝ ∞ (fixedBump : E4 → ℝ) := fixedBump.contDiff
  have hCut := ((hSmooth.differentiable (by simp) (scale n • x)).hasFDerivAt).comp x hMap
  change HasFDerivAt (cut n) _ x at hCut
  rw [hCut.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

private theorem cut_fderiv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (x : E4), ‖fderiv ℝ (cut n) x‖ ≤ M * scale n := by
  have hSmooth : ContDiff ℝ ∞ (fixedBump : E4 → ℝ) := fixedBump.contDiff
  have hComp : HasCompactSupport (fderiv ℝ (fixedBump : E4 → ℝ)) :=
    HasCompactSupport.fderiv ℝ fixedBump.hasCompactSupport
  obtain ⟨M, hM⟩ := hComp.exists_bound_of_continuous (hSmooth.continuous_fderiv (by simp))
  refine ⟨M, (norm_nonneg _).trans (hM (0 : E4)), fun n x => ?_⟩
  rw [cut_fderiv, norm_smul, Real.norm_of_nonneg (scale_positive n).le, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM (scale n • x)) (scale_positive n).le

run_cmd recordBoundary "ACTUAL_DILATED_CUTOFFS_AND_DECAYING_OPERATOR_DERIVATIVE_END"

private theorem basis_reconstruct (v : E4) : ∑ i : Fin 4, v i • basis i = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem norm_fderiv_le_coordinates (A : E4 →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i : Fin 4, |A (basis i)| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg (A (basis i)))
  intro v
  calc
    ‖A v‖ = ‖A (∑ i : Fin 4, v i • basis i)‖ :=
      congrArg (fun x : E4 => ‖A x‖) (basis_reconstruct v).symm
    _ = ‖∑ i : Fin 4, v i • A (basis i)‖ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 4, ‖v i • A (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, |A (basis i)| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |A (basis i)|]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem cutProduct_fderiv_pointwise {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (M : ℝ) (hM : ∀ (n : ℕ) (x : E4), ‖fderiv ℝ (cut n) x‖ ≤ M * scale n)
    (n : ℕ) (x : E4) :
    ‖fderiv ℝ (cutProduct g n) x‖ ≤
      (∑ i : Fin 4, |D g i x|) + (M * scale n) * |g x| := by
  have hChi : |cut n x| ≤ 1 := (abs_of_nonneg fixedBump.nonneg).trans_le fixedBump.le_one
  change ‖fderiv ℝ (fun y => cut n y * g y) x‖ ≤ _
  rw [fderiv_fun_mul ((cut_smooth n).differentiable (by simp) x)
    (hg.differentiable (by simp) x)]
  calc
    _ ≤ ‖cut n x • fderiv ℝ g x‖ + ‖g x • fderiv ℝ (cut n) x‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ g x‖ + (M * scale n) * |g x| := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hChi)
        (by rw [mul_comm (M * scale n)]; exact mul_le_mul_of_nonneg_left (hM n x) (abs_nonneg _))
    _ ≤ _ := add_le_add (norm_fderiv_le_coordinates (fderiv ℝ g x)) le_rfl

run_cmd recordBoundary "ORIGINAL_COORDINATE_OPERATOR_NORM_AND_POINTWISE_PRODUCT_BOUND_END"


private abbrev gradSum (p : NNReal) (g : E4 → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin 4, eLpNorm (D g i) (p : ENNReal) μ

private theorem cutProduct_fderiv_eLpNorm (p : NNReal) (hp : 1 ≤ p)
    {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (hgLp : MemLp g (p : ENNReal) μ)
    (hGrad : ∀ i : Fin 4, MemLp (D g i) (p : ENNReal) μ)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ (n : ℕ) (x : E4), ‖fderiv ℝ (cut n) x‖ ≤ M * scale n) (n : ℕ) :
    eLpNorm (fderiv ℝ (cutProduct g n)) (p : ENNReal) μ ≤
      gradSum p g + ENNReal.ofReal (M * scale n) * eLpNorm g (p : ENNReal) μ := by
  have hpE : (1 : ℝ≥0∞) ≤ (p : ENNReal) := by exact_mod_cast hp
  let sides (i : Fin 4) (x : E4) := ‖D g i x‖
  let error : E4 → ℝ := (M * scale n) • (fun x : E4 => ‖g x‖)
  have hMeas : AEStronglyMeasurable (fderiv ℝ (cutProduct g n)) μ :=
    ((cutProduct_smooth hg n).continuous_fderiv (by simp)).aestronglyMeasurable
  have hPt (x : E4) : ‖fderiv ℝ (cutProduct g n) x‖ ≤ ((∑ i : Fin 4, sides i) + error) x := by
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sides, error,
      Real.norm_eq_abs] using cutProduct_fderiv_pointwise hg M hM n x
  have hSides : eLpNorm (∑ i : Fin 4, sides i) (p : ENNReal) μ ≤ gradSum p g := by
    calc
      _ ≤ ∑ i : Fin 4, eLpNorm (sides i) (p : ENNReal) μ := eLpNorm_sum_le hpE
      _ = _ := Finset.sum_congr rfl fun i _ => eLpNorm_norm (D g i) (hGrad i).aestronglyMeasurable
  have hError : eLpNorm error (p : ENNReal) μ =
      ENNReal.ofReal (M * scale n) * eLpNorm g (p : ENNReal) μ := by
    change eLpNorm ((M * scale n) • (fun x : E4 => ‖g x‖)) (p : ENNReal) μ = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (mul_nonneg hM0 (scale_positive n).le),
      eLpNorm_norm g hgLp.aestronglyMeasurable]
  calc
    _ ≤ eLpNorm ((∑ i : Fin 4, sides i) + error) (p : ENNReal) μ := eLpNorm_mono_real hMeas hPt
    _ ≤ eLpNorm (∑ i : Fin 4, sides i) (p : ENNReal) μ + eLpNorm error (p : ENNReal) μ :=
      eLpNorm_add_le hpE
    _ ≤ _ := add_le_add hSides hError.le

run_cmd recordBoundary "ACTUAL_FINITE_GRADIENT_SEMINORM_AND_DECAYING_ERROR_END"

private theorem cutoff_sobolev_limit (p pstar : NNReal) (hp : 1 ≤ p)
    (hRelation : ((pstar : ℝ)⁻¹ = (p : ℝ)⁻¹ - (4 : ℝ)⁻¹))
    {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (hgLp : MemLp g (p : ENNReal) μ)
    (hGrad : ∀ i : Fin 4, MemLp (D g i) (p : ENNReal) μ) :
    MemLp g (pstar : ENNReal) μ ∧ eLpNorm g (pstar : ENNReal) μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ (p : ℝ) : ENNReal) * gradSum p g := by
  obtain ⟨M, hM0, hM⟩ := cut_fderiv_bound
  let C : ℝ≥0∞ := eLpNormLESNormFDerivOfEqInnerConst μ (p : ℝ)
  let B := gradSum p g
  let G := eLpNorm g (p : ENNReal) μ
  let bound (n : ℕ) := C * (B + ENNReal.ofReal (M * scale n) * G)
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hDimPos : 0 < Module.finrank ℝ E4 := by rw [hDim]; norm_num
  have hExponent :
      (pstar : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E4 : ℝ)⁻¹ := by
    simpa only [hDim, Nat.cast_ofNat] using hRelation
  have hOne (n : ℕ) : eLpNorm (cutProduct g n) (pstar : ENNReal) μ ≤ bound n := by
    have hSmooth : ContDiff ℝ 1 (cutProduct g n) := (cutProduct_smooth hg n).of_le (by simp)
    have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := μ)
      hSmooth (cutProduct_compact g n) hp hDimPos hExponent
    exact hSob.trans (by
      unfold bound
      gcongr
      exact cutProduct_fderiv_eLpNorm p hp hg hgLp hGrad M hM0 hM n)
  have hMScale : Tendsto (fun n : ℕ => M * scale n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul scale_tendsto_zero
  have hOfReal : Tendsto (fun n : ℕ => ENNReal.ofReal (M * scale n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMScale
  have hErr : Tendsto (fun n : ℕ => ENNReal.ofReal (M * scale n) * G) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, G] using
      (ENNReal.continuous_mul_const hgLp.eLpNorm_ne_top).continuousAt.tendsto.comp hOfReal
  have hBound : Tendsto bound atTop (𝓝 (C * B)) := by
    simpa only [Function.comp_def, add_zero, bound] using
      (ENNReal.continuous_const_mul (a := C) ENNReal.coe_ne_top).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := B)).add hErr)
  have hgMeas : AEStronglyMeasurable g μ := hg.continuous.aestronglyMeasurable
  have hCutMeas (n : ℕ) : AEStronglyMeasurable (cutProduct g n) μ :=
    (cutProduct_smooth hg n).continuous.aestronglyMeasurable
  have hLim : eLpNorm g (pstar : ENNReal) μ ≤ atTop.liminf
      (fun n => eLpNorm (cutProduct g n) (pstar : ENNReal) μ) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm hCutMeas g hgMeas (Eventually.of_forall (cutProduct_tendsto g))
  have hFinal : eLpNorm g (pstar : ENNReal) μ ≤ C * B := calc
    _ ≤ _ := hLim
    _ ≤ atTop.liminf bound := liminf_le_liminf (Eventually.of_forall hOne)
    _ = _ := hBound.liminf_eq
  have hB : B < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => (hGrad i).eLpNorm_lt_top
  exact ⟨memLp_iff.mpr (hFinal.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hB)), hFinal⟩

run_cmd recordBoundary "ACTUAL_HAAR_GNS_AND_LIMINF_ON_SMOOTH_NONCOMPACT_INPUT_END"

theorem original_four_coordinate_smooth_homogeneous_sobolev :
    let μ : Measure E4 := volume;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      ∀ (p pstar : NNReal), 1 ≤ p → p < 4 → 0 < pstar →
        ((pstar : ℝ)⁻¹ = (p : ℝ)⁻¹ - (4 : ℝ)⁻¹) →
        ∀ g : E4 → ℝ, ContDiff ℝ ∞ g → MemLp g (p : ENNReal) μ →
          (∀ i : Fin 4, MemLp (D g i) (p : ENNReal) μ) →
          MemLp g (pstar : ENNReal) μ ∧
          eLpNorm g (pstar : ENNReal) μ ≤
            (eLpNormLESNormFDerivOfEqInnerConst μ (p : ℝ) : ENNReal) *
              ∑ i : Fin 4, eLpNorm (D g i) (p : ENNReal) μ := by
  intro μ D p pstar hp _hpLt _hpstar hRelation g hg hgLp hGrad
  exact cutoff_sobolev_limit p pstar hp hRelation hg hgLp hGrad

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevNoncompact
