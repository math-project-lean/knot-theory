import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalWeakEquationTestsWithItsEntireActualAngularGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasActualSmoothFiniteModeCutoffApproximants

universe u

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

open Function
open scoped FourierTransform

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1197:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev TimeL2 (V : Type*) [NormedAddCommGroup V] := Lp (α := ℝ) V 2 volume
private abbrev STime := SchwartzMap ℝ ℂ
private abbrev D := SchwartzMap.derivCLM ℂ ℂ

private theorem l2_dominated {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]
    {μ : Measure A} {f : ℕ → A → V} {g : A → V} {B : A → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) (hB : MemLp B 2 μ)
    (hb : ∀ n t, ‖f n t - g t‖ ≤ ‖B t‖)
    (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
  have htInt : Tendsto (fun n => ∫⁻ t, ‖f n t - g t‖ₑ ^ (2 : ℕ) ∂μ) atTop (𝓝 0) := by
    have hfin : (∫⁻ t, ‖B t‖ₑ ^ (2 : ℕ) ∂μ) ≠ ⊤ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hB.eLpNorm_lt_top
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, lt_top_iff_ne_top] using h
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n t => ‖f n t - g t‖ₑ ^ (2 : ℕ)) (f := fun _ => 0)
      (fun t => ‖B t‖ₑ ^ (2 : ℕ))
      (fun n => ((hf n).sub hg).aestronglyMeasurable.enorm.pow_const 2)
      (fun n => Eventually.of_forall fun t => pow_le_pow_left' (enorm_le_iff_norm_le.mpr (hb n t)) 2)
      hfin (Eventually.of_forall fun t => by
        have hconst : Tendsto (fun _ : ℕ => g t) atTop (𝓝 (g t)) := tendsto_const_nhds
        have hz : Tendsto (fun n => f n t - g t) atTop (𝓝 0) := by
          simpa only [sub_self] using (ht t).sub hconst
        have hPow := (ENNReal.continuous_rpow_const (y := 2)).tendsto (‖(0 : V)‖ₑ)
        simpa only [Function.comp_def, enorm_zero, ENNReal.rpow_two,
          zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          hPow.comp ((continuous_enorm.tendsto (0 : V)).comp hz))
    simpa only [lintegral_zero] using h
  have hpow : Tendsto (fun n => (∫⁻ t, ‖f n t - g t‖ₑ ^ (2 : ℕ) ∂μ) ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0 |>.comp htInt
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h
  convert hpow using 1
  funext n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ((hf n).sub hg).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply]

private def scalarAngleWeight (w ξ : ℝ) : ℝ := 1 + ((2 * Real.pi) * ξ)^2 + w^2

private def source (w : ℝ) (s : STime) : STime := ((1 + w ^ 2 : ℝ) : ℂ) • s - D (D s)

private theorem fourier_D (s : STime) (t : ℝ) :
    𝓕 (D s) t = (Complex.I * (((2 * Real.pi) * t : ℝ) : ℂ)) * 𝓕 s t := by
  rw [show D s = SchwartzMap.derivCLM ℂ ℂ s from rfl, schwartz_fourier_deriv_apply]
  push_cast
  ring

private theorem fourier_source (w : ℝ) (s : STime) (t : ℝ) :
    𝓕 (source w s) t = (scalarAngleWeight w t : ℂ) * 𝓕 s t := by
  change SchwartzMap.fourierTransformCLM ℂ (source w s) t = _
  rw [source, map_sub, map_smul, sub_apply, smul_apply]
  change ((1 + w ^ 2 : ℝ) : ℂ) * 𝓕 s t - 𝓕 (D (D s)) t = _
  rw [fourier_D, fourier_D]
  simp only [scalarAngleWeight]
  push_cast
  calc
    _ = ((1 + (w : ℂ)^2) - Complex.I^2 * ((2 * (Real.pi : ℂ) * (t : ℂ))^2)) * 𝓕 s t := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem scalar_weight_pos (w t : ℝ) : 0 < scalarAngleWeight w t := by
  unfold scalarAngleWeight
  positivity

private theorem scalarSource_dense (w : ℝ) : DenseRange (fun s : STime => (source w s).toLp 2) := by
  have hF : DenseRange (fun s : STime => (𝓕 (source w s)).toLp 2) := by
    intro f
    refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
    obtain ⟨g,hgC,hgS,hgε⟩ := (Lp.memLp f).exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
    let g₁ : ℝ → ℂ := fun t => g t * ((scalarAngleWeight w t)⁻¹ : ℝ)
    have hw : ContDiff ℝ ∞ (scalarAngleWeight w) := by unfold scalarAngleWeight; fun_prop
    have hg₁S : ContDiff ℝ ∞ g₁ := hgS.mul (Complex.ofRealCLM.contDiff.comp
      (hw.inv fun t => (scalar_weight_pos w t).ne'))
    have hg₁C : HasCompactSupport g₁ := hgC.mul_right
    let s : STime := 𝓕⁻ (hg₁C.toSchwartzMap hg₁S)
    have hs (t : ℝ) : 𝓕 (source w s) t = g t := by
      rw [fourier_source]
      have h1 : 𝓕 s t = g₁ t := by simp [s]
      rw [h1]
      have hn : (scalarAngleWeight w t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scalar_weight_pos w t).ne'
      change (scalarAngleWeight w t : ℂ) * (g t * ((scalarAngleWeight w t)⁻¹ : ℝ)) = g t
      rw [Complex.ofReal_inv]
      calc
        _ = ((scalarAngleWeight w t : ℂ) * (scalarAngleWeight w t : ℂ)⁻¹) * g t := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
    refine ⟨(𝓕 (source w s)).toLp 2, ⟨s,rfl⟩, ?_⟩
    rw [Metric.mem_closedBall', Lp.dist_def]
    have hae : (fun t : ℝ => f t - (𝓕 (source w s)).toLp 2 volume t) =ᵐ[volume]
        (fun t : ℝ => f t - g t) := by
      filter_upwards [(𝓕 (source w s)).coeFn_toLp 2 volume] with t ht
      rw [ht, hs]
    change (eLpNorm (fun t : ℝ => f t - (𝓕 (source w s)).toLp 2 volume t) 2 volume).toReal ≤ ε
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgε).trans_eq (ENNReal.toReal_ofReal hε.le)
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have h := F.symm.surjective.denseRange
  have hc := h.comp hF F.symm.continuous
  convert hc using 1
  funext s
  change (source w s).toLp 2 = F.symm ((𝓕 (source w s)).toLp 2)
  rw [← SchwartzMap.toLp_fourier_eq]
  exact (F.symm_apply_apply _).symm

run_cmd recordBoundary "SAME_SCALAR_SCHWARTZ_FOURIER"

private theorem smooth_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp h).2

private theorem deriv_cutoff_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ → ℝ} {f : ℝ → V} (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun y => c y • f y) t = c t • deriv f t + deriv c t • f t :=
  deriv_fun_smul (hc.differentiable (by simp) t) (hf.differentiable (by simp) t)

private theorem deriv2_cutoff_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ → ℝ} {f : ℝ → V} (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (deriv (fun y => c y • f y)) t =
      c t • deriv (deriv f) t + (2 * deriv c t) • deriv f t + deriv (deriv c) t • f t := by
  let p : ℝ → V := c • deriv f
  let q : ℝ → V := deriv c • f
  have hp : DifferentiableAt ℝ p t :=
    ((hc.smul (smooth_deriv hf)).differentiable (by simp)) t
  have hq : DifferentiableAt ℝ q t :=
    (((smooth_deriv hc).smul hf).differentiable (by simp)) t
  have h : deriv (fun y => c y • f y) = p + q := funext (deriv_cutoff_smul hc hf)
  have h₁ : deriv p t = c t • deriv (deriv f) t + deriv c t • deriv f t :=
    deriv_cutoff_smul hc (smooth_deriv hf) t
  have h₂ : deriv q t = deriv c t • deriv f t + deriv (deriv c) t • f t :=
    deriv_cutoff_smul (smooth_deriv hc) hf t
  calc
    _ = deriv (p + q) t := congrArg (fun g : ℝ → V => deriv g t) h
    _ = deriv p t + deriv q t := deriv_add hp hq
    _ = _ := by rw [h₁,h₂,two_mul,add_smul]; abel

private def baseCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
private def smallScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
private def timeCutoff (n : ℕ) (t : ℝ) : ℝ := baseCutoff (smallScale n * t)

private theorem smallScale_pos (n : ℕ) : 0 < smallScale n := by unfold smallScale; positivity

private theorem smallScale_le_one (n : ℕ) : smallScale n ≤ 1 := by
  unfold smallScale
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))

private theorem timeCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (timeCutoff n) :=
  baseCutoff.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem timeCutoff_compact (n : ℕ) : HasCompactSupport (timeCutoff n) := by
  change HasCompactSupport (fun t : ℝ => baseCutoff (smallScale n • t))
  exact HasCompactSupport.comp_smul (f := (baseCutoff : ℝ → ℝ))
    baseCutoff.hasCompactSupport (c := smallScale n) (smallScale_pos n).ne'

private theorem deriv_scaled (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun x => f (c * x)) t = c * deriv f (c * t) :=
  deriv_comp_mul_left c f t

private theorem timeCutoff_bounds :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ n t,
      ‖timeCutoff n t‖ ≤ 1 ∧ ‖deriv (timeCutoff n) t‖ ≤ C₁ ∧
      ‖deriv (deriv (timeCutoff n)) t‖ ≤ C₂ := by
  let b : ℝ → ℝ := baseCutoff
  have hb : ContDiff ℝ ∞ b := baseCutoff.contDiff
  obtain ⟨C₁,hC₁⟩ := baseCutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (smooth_deriv hb).continuous
  obtain ⟨C₂,hC₂⟩ := baseCutoff.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (smooth_deriv (smooth_deriv hb)).continuous
  refine ⟨C₁,C₂,(norm_nonneg _).trans (hC₁ 0),(norm_nonneg _).trans (hC₂ 0),?_⟩
  intro n t
  have ha := smallScale_pos n
  have ha1 := smallScale_le_one n
  have hD : deriv (timeCutoff n) = fun t => smallScale n * deriv b (smallScale n * t) :=
    funext (deriv_scaled (smallScale n) b)
  have hD2 : deriv (deriv (timeCutoff n)) t =
      smallScale n * (smallScale n * deriv (deriv b) (smallScale n * t)) := by
    rw [hD, deriv_const_mul_field, deriv_scaled _ (deriv b)]
  refine ⟨?_,?_,?_⟩
  · change ‖b (smallScale n * t)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg baseCutoff.nonneg]
    exact baseCutoff.le_one
  · rw [hD, norm_mul, Real.norm_eq_abs (smallScale n), abs_of_pos ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans (hC₁ _)
  · rw [hD2, norm_mul, norm_mul, Real.norm_eq_abs (smallScale n), abs_of_pos ha]
    exact (mul_le_of_le_one_left (mul_nonneg ha.le (norm_nonneg _)) ha1).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ha1).trans (hC₂ _))

private theorem timeCutoff_eventually_one (t : ℝ) :
    ∀ᶠ n in atTop, timeCutoff n =ᶠ[𝓝 t] (fun _ => 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hDen : 0 < (n : ℝ)+1 := by positivity
  have hsmall : |smallScale n * t| < 1 := by
    rw [abs_mul, abs_of_pos (smallScale_pos n), smallScale, inv_mul_eq_div, div_lt_one hDen]
    exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  have hmem : smallScale n * t ∈ Metric.ball 0 baseCutoff.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hsmall
  exact (baseCutoff.eventuallyEq_one_of_mem_ball hmem).comp_tendsto
    ((continuous_const.mul continuous_id).continuousAt :
      ContinuousAt (fun x : ℝ => smallScale n * x) t)

private def truncateSchwartz (s : STime) (n : ℕ) : STime :=
  (HasCompactSupport.smul_right (f' := (s : ℝ → ℂ)) (timeCutoff_compact n)).toSchwartzMap
    ((timeCutoff_smooth n).smul (s.smooth ⊤))

private theorem source_read (w : ℝ) (s : STime) (t : ℝ) :
    source w s t = (1 + w ^ 2) • s t - deriv (deriv (s : ℝ → ℂ)) t := by
  simp only [source, sub_apply, smul_apply, SchwartzMap.derivCLM_apply]
  rfl

private theorem compactSource_limit (w : ℝ) (s : STime) :
    Tendsto (fun n => (source w (truncateSchwartz s n)).toLp 2) atTop (𝓝 ((source w s).toLp 2)) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hC⟩ := timeCutoff_bounds
  let B (t : ℝ) := (2 * (1 + w^2) + C₂) * ‖s t‖ +
    (2 * C₁) * ‖D s t‖ + 2 * ‖D (D s) t‖
  have hB : MemLp B 2 volume :=
    ((((s.memLp 2).norm.const_mul _).add (((D s).memLp 2).norm.const_mul _))).add
      (((D (D s)).memLp 2).norm.const_mul _)
  have hpoint (n : ℕ) (t : ℝ) :
      ‖source w (truncateSchwartz s n) t - source w s t‖ ≤ ‖B t‖ := by
    obtain ⟨h0,h1,h2⟩ := hC n t
    have hs1 : deriv (s : ℝ → ℂ) t = D s t := rfl
    have hs2 : deriv (deriv (s : ℝ → ℂ)) t = D (D s) t := rfl
    have hmain : source w (truncateSchwartz s n) t =
        (1 + w^2) • (timeCutoff n t • s t) -
          (timeCutoff n t • D (D s) t + (2 * deriv (timeCutoff n) t) • D s t +
            deriv (deriv (timeCutoff n)) t • s t) := by
      rw [source_read]
      change (1 + w^2) • (timeCutoff n t • s t) -
        deriv (deriv (fun x => timeCutoff n x • s x)) t = _
      rw [deriv2_cutoff_smul (timeCutoff_smooth n) (s.smooth ⊤), hs1, hs2]
    have hsum : 0 ≤ B t := by dsimp [B]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hsum]
    calc
      _ ≤ ‖source w (truncateSchwartz s n) t‖ + ‖source w s t‖ := norm_sub_le ..
      _ ≤ B t := by
        rw [hmain,source_read,hs2]
        refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
        refine (add_le_add (add_le_add le_rfl
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))) le_rfl).trans ?_
        simp only [norm_smul, norm_mul, Real.norm_eq_abs (1+w^2),
          abs_of_nonneg (by positivity : 0 ≤ 1+w^2), Real.norm_eq_abs (2 : ℝ), abs_two]
        dsimp only [B]
        nlinarith only [mul_le_mul_of_nonneg_right h0 (norm_nonneg (s t)),
          mul_le_mul_of_nonneg_right h0 (norm_nonneg (D (D s) t)),
          mul_le_mul_of_nonneg_right h1 (norm_nonneg (D s t)),
          mul_le_mul_of_nonneg_right h2 (norm_nonneg (s t)),
          mul_nonneg (show 0 ≤ 1+w^2 by positivity)
            (sub_nonneg.mpr (mul_le_mul_of_nonneg_right h0 (norm_nonneg (s t))))]
  have ht (t : ℝ) : Tendsto (fun n => source w (truncateSchwartz s n) t) atTop
      (𝓝 (source w s t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [timeCutoff_eventually_one t] with n hn
    have he : (truncateSchwartz s n : ℝ → ℂ) =ᶠ[𝓝 t] (s : ℝ → ℂ) := hn.mono fun x hx => by
      change timeCutoff n x • s x = s x
      rw [show timeCutoff n x = 1 from hx, one_smul]
    rw [source_read, source_read, he.eq_of_nhds, he.deriv.deriv_eq]
  simpa only [SchwartzMap.toLp] using l2_dominated
    (fun n => (source w (truncateSchwartz s n)).memLp 2 (volume : Measure ℝ))
    ((source w s).memLp 2 volume) hB hpoint ht

private theorem compactScalarSource_dense (w : ℝ) :
    DenseRange (fun s : {s : STime // HasCompactSupport (s : ℝ → ℂ)} =>
      (source w s.val).toLp 2) := by
  intro f
  apply closure_minimal (s := Set.range (fun s : STime => (source w s).toLp 2)) _ isClosed_closure
    (scalarSource_dense w f)
  rintro _ ⟨s,rfl⟩
  refine mem_closure_of_tendsto (compactSource_limit w s) (Eventually.of_forall fun n => ?_)
  exact ⟨⟨truncateSchwartz s n, (timeCutoff_compact n).smul_right⟩,rfl⟩

run_cmd recordBoundary "DENSE_ACTUAL_COMPACT_TIME_SOURCES"

section FiniteModes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def takeMode (b : HilbertBasis ℕ ℂ V) (j : ℕ) : TimeL2 V →L[ℂ] TimeL2 ℂ :=
  (innerSL ℂ (b j)).compLpL 2 volume

private def putMode (v : V) : TimeL2 ℂ →L[ℂ] TimeL2 V :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLpL 2 volume

omit [CompleteSpace V] in
private theorem takeMode_read (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeL2 V) :
    (fun t => takeMode b j f t) =ᵐ[volume] fun t => b.repr (f t) j := by
  simpa only [takeMode, innerSL_apply_apply, HilbertBasis.repr_apply_apply] using
    (innerSL ℂ (b j)).coeFn_compLpL (p := 2) f

omit [CompleteSpace V] in
private theorem putMode_read (v : V) (f : TimeL2 ℂ) :
    (fun t => putMode v f t) =ᵐ[volume] fun t => f t • v := by
  simpa only [putMode, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
    ((ContinuousLinearMap.id ℂ ℂ).smulRight v).coeFn_compLpL (p := 2) f

private def assemble (b : HilbertBasis ℕ ℂ V) (N : ℕ) (f : ℕ → TimeL2 ℂ) : TimeL2 V :=
  ∑ j ∈ Finset.range N, putMode (b j) (f j)

omit [CompleteSpace V] in
private theorem assemble_read (b : HilbertBasis ℕ ℂ V) (N : ℕ) (f : ℕ → TimeL2 ℂ) :
    (fun t => assemble b N f t) =ᵐ[volume] fun t => ∑ j ∈ Finset.range N, f j t • b j := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : ℕ, putMode (b j) (f j) t = f j t • b j :=
    ae_all_iff.2 fun j => putMode_read (b j) (f j)
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun j => putMode (b j) (f j)), h]
    with t ht h'
  exact ht.trans (Finset.sum_congr rfl fun j _ => h' j)

omit [CompleteSpace V] in
private theorem assemble_schwartz_read (b : HilbertBasis ℕ ℂ V) (N : ℕ) (s : ℕ → STime) :
    (fun t => assemble b N (fun j => (s j).toLp 2) t) =ᵐ[volume]
      fun t => ∑ j ∈ Finset.range N, s j t • b j := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : ℕ, (s j).toLp 2 volume t = s j t :=
    ae_all_iff.2 fun j => (s j).coeFn_toLp 2 volume
  filter_upwards [assemble_read b N (fun j => (s j).toLp 2),h] with t ht h'
  exact ht.trans (Finset.sum_congr rfl fun j _ => congrArg (fun c : ℂ => c • b j) (h' j))

omit [CompleteSpace V] in
private theorem coefficient_of_finite_sum (b : HilbertBasis ℕ ℂ V) (N : ℕ)
    (c : ℕ → ℂ) (j : ℕ) :
    b.repr (∑ i ∈ Finset.range N, c i • b i) j = if j < N then c j else 0 := by
  classical
  simp only [map_sum, lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul,
    Pi.smul_apply, b.repr_self, lp.single_apply, smul_eq_mul]
  by_cases h : j < N
  · rw [ite_eq_left h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun hm => (hm (Finset.mem_range.mpr h)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i hi => by
      have hij : j ≠ i := fun he => h (he ▸ Finset.mem_range.mp hi)
      simp [hij]

omit [CompleteSpace V] in
private theorem take_assemble (b : HilbertBasis ℕ ℂ V) (N : ℕ)
    (f : ℕ → TimeL2 ℂ) (j : ℕ) :
    takeMode b j (assemble b N f) = if j < N then f j else 0 := by
  apply Lp.ext
  filter_upwards [takeMode_read b j (assemble b N f),assemble_read b N f,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t hs ht hz
  rw [hs,ht,coefficient_of_finite_sum]
  by_cases hj : j < N
  · simp [hj]
  · simp [hj]

omit [CompleteSpace V] in
private theorem projection_converges (b : HilbertBasis ℕ ℂ V) (f : TimeL2 V) :
    Tendsto (fun N => assemble b N (fun j => takeMode b j f)) atTop (𝓝 f) := by
  let g (n : ℕ) (t : ℝ) := ∑ j ∈ Finset.range n, b.repr (f t) j • b j
  have hRead (n : ℕ) :
      (fun t => assemble b n (fun j => takeMode b j f) t) =ᵐ[volume] g n := by
    have ht : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : ℕ, takeMode b j f t = b.repr (f t) j :=
      ae_all_iff.2 fun j => takeMode_read b j f
    filter_upwards [assemble_read b n (fun j => takeMode b j f),ht] with t hn ht
    exact hn.trans (Finset.sum_congr rfl fun j _ => congrArg (fun x : ℂ => x • b j) (ht j))
  have hg (n : ℕ) : MemLp (g n) 2 volume :=
    (Lp.memLp (assemble b n (fun j => takeMode b j f))).ae_eq (hRead n)
  have hc (n : ℕ) : (hg n).toLp _ = assemble b n (fun j => takeMode b j f) :=
    Lp.ext ((hg n).coeFn_toLp.trans (hRead n).symm)
  have hf : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
  have hlim := l2_dominated hg (Lp.memLp f) (Lp.memLp f).norm (fun n t => ?_) (fun t => ?_)
  · simpa only [hc,hf] using hlim
  · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← b.repr.norm_map (g n t - f t),
      ← b.repr.norm_map (f t)]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro j
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    change ‖b.repr (∑ i ∈ Finset.range n, b.repr (f t) i • b i) j - b.repr (f t) j‖ ≤ _
    rw [coefficient_of_finite_sum]
    split <;> simp
  · exact (b.hasSum_repr (f t)).tendsto_sum_nat

private abbrev CompactTime := {s : STime // HasCompactSupport (s : ℝ → ℂ)}

private def assembledSource (b : HilbertBasis ℕ ℂ V) (w : ℕ → ℝ)
    (q : ℕ × (ℕ → CompactTime)) : TimeL2 V :=
  assemble b q.1 (fun j => (source (w j) (q.2 j).val).toLp 2)

omit [CompleteSpace V] in
private theorem assembledSource_dense (b : HilbertBasis ℕ ℂ V) (w : ℕ → ℝ) :
    DenseRange (assembledSource b w) := by
  intro f
  refine isClosed_closure.mem_of_tendsto (projection_converges b f)
    (Eventually.of_forall fun N => ?_)
  have hMode (j : ℕ) : ∃ s : ℕ → CompactTime,
      Tendsto (fun n => (source (w j) (s n).val).toLp 2) atTop (𝓝 (takeMode b j f)) := by
    obtain ⟨g,hg,hlim⟩ := mem_closure_iff_seq_limit.mp (compactScalarSource_dense (w j) (takeMode b j f))
    choose s hs using hg
    exact ⟨s,by simpa only [hs] using hlim⟩
  choose s hs using hMode
  have hlim : Tendsto (fun n => assembledSource b w (N,fun j => s j n)) atTop
      (𝓝 (assemble b N (fun j => takeMode b j f))) := by
    apply tendsto_finsetSum
    intro j _
    exact (putMode (b j)).continuous.continuousAt.tendsto.comp (hs j)
  refine mem_closure_of_tendsto (s := Set.range (assembledSource b w)) hlim ?_
  exact Eventually.of_forall fun n => Set.mem_range_self (N,fun j => s j n)

private theorem fourier_assemble_slice (b : HilbertBasis ℕ ℂ V) (N : ℕ) (s : ℕ → STime) (j : ℕ) :
    (fun t => scalarFourierModes b (assemble b N (fun i => (s i).toLp 2)) (t,j))
      =ᵐ[volume] fun t => if j < N then 𝓕 (s j) t else 0 := by
  let f : TimeL2 V := assemble b N (fun i => (s i).toLp 2)
  have h₁ : (fun t : ℝ => scalarFourierModes b f (t,j)) =ᵐ[volume]
      (fun t : ℝ => (Lp.fourierTransformₗᵢ ℝ ℂ) (takeMode b j f) t) :=
    scalarFourierModes_slice_scalar b f j
  refine Filter.EventuallyEq.trans h₁ ?_
  have hTake : takeMode b j f = if j < N then (s j).toLp 2 else 0 :=
    take_assemble b N (fun i => (s i).toLp 2) j
  rw [hTake]
  by_cases hj : j < N
  · simp only [ite_eq_left hj]
    have hF : (Lp.fourierTransformₗᵢ ℝ ℂ) ((s j).toLp 2) = (𝓕 (s j)).toLp 2 :=
      SchwartzMap.toLp_fourier_eq (s j)
    rw [hF]
    exact (𝓕 (s j)).coeFn_toLp 2 volume
  · simp only [ite_eq_right hj,map_zero]
    exact Lp.coeFn_zero ℂ 2 volume

private theorem eq_of_joint_slices (b : HilbertBasis ℕ ℂ V) {f g : TimeL2 V}
    (h : ∀ j, (fun t => scalarFourierModes b f (t,j)) =ᵐ[volume]
      fun t => scalarFourierModes b g (t,j)) : f = g := by
  have hJ (j : ℕ) : takeMode b j f = takeMode b j g := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    apply Lp.ext
    exact (scalarFourierModes_slice_scalar b f j).symm.trans
      ((h j).trans (scalarFourierModes_slice_scalar b g j))
  have hMode (j : ℕ) : (fun t => b.repr (f t) j) =ᵐ[volume] fun t => b.repr (g t) j := by
    have hf := (takeMode_read b j f).symm
    rw [hJ j] at hf
    exact hf.trans (takeMode_read b j g)
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hMode] with t ht
  exact b.repr.injective (Subtype.ext (funext ht))

private theorem symbol_on_sources (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
    (e : Bool) (T : TimeL2 V →L[ℂ] TimeL2 V) (m : ℝ × ℕ → ℂ)
    (hT : ∀ f : TimeL2 V, (fun a => scalarFourierModes b (T f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a)
    (N : ℕ) (s : ℕ → CompactTime) (g : ℕ → STime)
    (hg : ∀ j t, 𝓕 (g j) t =
      m (t,j) * (scalarAngleWeight (freq e j) t : ℂ) * 𝓕 (s j).val t) :
    T (assembledSource b (freq e) (N,s)) = assemble b N (fun j => (g j).toLp 2) := by
  let src := assembledSource b (freq e) (N,s)
  apply eq_of_joint_slices b
  intro j
  have hTime := Measure.ae_ae_of_ae_prod (hT src)
  filter_upwards [hTime, fourier_assemble_slice b N (fun j => source (freq e j) (s j).val) j,
    fourier_assemble_slice b N g j] with t ht hs hg'
  have hm := Measure.ae_count_iff.mp ht j
  change scalarFourierModes b (T src) (t,j) = m (t,j) * scalarFourierModes b src (t,j) at hm
  rw [hm,hg']
  change scalarFourierModes b src (t,j) = _ at hs
  rw [hs]
  by_cases hj : j < N
  · simp only [ite_eq_left hj,fourier_source,hg,mul_assoc]
  · simp only [ite_eq_right hj,mul_zero]

end FiniteModes
run_cmd recordBoundary "TRUE_FINITE_MODAL_INPUTS_AND_THEIR_SIX_SLOTS"

private theorem bounded_time_multiplier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℝ → ℝ) (hc : Continuous c) (C : ℝ) (hC : ∀ t, ‖c t‖ ≤ C) :
    ∃ M : TimeL2 V →L[ℂ] TimeL2 V, ∀ f : TimeL2 V,
      (fun t => M f t) =ᵐ[volume] fun t => (c t : ℂ) • f t := by
  have hm (f : TimeL2 V) : MemLp (fun t => (c t : ℂ) • f t) 2 volume :=
    (Lp.memLp f).of_le_mul ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun t => by
        rw [norm_smul,Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))
  let M (f : TimeL2 V) : TimeL2 V := (hm f).toLp _
  have hM (f : TimeL2 V) :
      (fun t => M f t) =ᵐ[volume] fun t => (c t : ℂ) • f t := (hm f).coeFn_toLp
  let L : TimeL2 V →ₗ[ℂ] TimeL2 V :=
    { toFun := M
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hM (f+g),hM f,hM g,Lp.coeFn_add f g,Lp.coeFn_add (M f) (M g)]
          with t hfg hf hg hAdd hMAdd
        change M (f+g) t = (M f+M g) t
        change (f+g) t = f t+g t at hAdd
        change (M f+M g) t = M f t+M g t at hMAdd
        rw [hfg,hMAdd,hAdd,smul_add,hf,hg]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hM (a • f),hM f,Lp.coeFn_smul a f,Lp.coeFn_smul a (M f)]
          with t haf hf ha hMa
        change M (a • f) t = (a • M f) t
        change (a • f) t = a • f t at ha
        change (a • M f) t = a • M f t at hMa
        rw [haf,hMa,ha,hf,smul_comm] }
  refine ⟨L.mkContinuous C ?_,hM⟩
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM f] with t ht
  change ‖M f t‖ ≤ C * ‖f t‖
  rw [ht,norm_smul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

private theorem limit_of_represented_l2 {V : Type*} [NormedAddCommGroup V]
    {F : ℕ → TimeL2 V} {G : TimeL2 V} {f : ℕ → ℝ → V} {g : ℝ → V}
    (hF : ∀ n, (fun t => F n t) =ᵐ[volume] f n) (hG : (fun t => G t) =ᵐ[volume] g)
    (hLim : Tendsto F atTop (𝓝 G)) :
    (∀ n, MemLp (f n) 2 volume) ∧
      Tendsto (fun n => eLpNorm (fun t => f n t - g t) 2 volume) atTop (𝓝 0) := by
  refine ⟨fun n => (Lp.memLp (F n)).ae_eq (hF n), ?_⟩
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 hLim).congr
  intro n
  exact eLpNorm_congr_ae ((hF n).sub hG)

private theorem fourier_schwartz_smul (a : ℂ) (s : STime) (t : ℝ) :
    𝓕 (a • s) t = a * 𝓕 s t := by
  change SchwartzMap.fourierTransformCLM ℂ (a • s) t = _
  rw [map_smul,smul_apply]
  rfl

private theorem cancel_complex_weight (m q : ℂ) (hq : q ≠ 0) : m / q * q = m := by
  field_simp

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2600000 in
theorem same_normal_inverse_cutoff_is_approximated_in_all_six_actual_jets_by_smooth_finite_angular_modes :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y : V, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
  let dt := (volume : Measure ℝ);
  let L := Lp (α := ℝ) V 2 dt;
  let F := scalarFourierModes b;
  let q := normalWeight freq e;
  let τ := normalTimeFrequency;
  let ang := fun a : ℝ × ℕ => freq e a.2;
  ∀ (T0 Tt Ttt Tw Ttw Tww : L →L[ℂ] L),
    (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
      fun a => (q a : ℂ)⁻¹ * F f a) →
    (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
      fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
    (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
      fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
    (∀ f : L, (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure]
      fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) →
    (∀ f : L, (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
      fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) →
    (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
      fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
    ∀ (U : Set ℝ) (χ : ℝ → ℝ), IsOpen U → ContDiff ℝ ∞ χ →
      (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) → tsupport χ ⊆ U →
      HasCompactSupport (deriv χ) →
    ∀ f : L,
      let u0 := fun t : ℝ => (χ t : ℂ) • T0 f t;
      let ut := fun t : ℝ => (χ t : ℂ) • Tt f t + ((deriv χ t : ℝ) : ℂ) • T0 f t;
      let utt := fun t : ℝ => (χ t : ℂ) • Ttt f t +
        ((2 * deriv χ t : ℝ) : ℂ) • Tt f t + ((deriv (deriv χ) t : ℝ) : ℂ) • T0 f t;
      let uw := fun t : ℝ => (χ t : ℂ) • Tw f t;
      let utw := fun t : ℝ => (χ t : ℂ) • Ttw f t + ((deriv χ t : ℝ) : ℂ) • Tw f t;
      let uww := fun t : ℝ => (χ t : ℂ) • Tww f t;
      ∃ (N : ℕ → ℕ) (φ : ℕ → ℕ → ℝ → ℂ),
        (∀ n j, j < N n → ContDiff ℝ ∞ (φ n j) ∧ HasCompactSupport (φ n j) ∧
          tsupport (φ n j) ⊆ U) ∧
        let v0 := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (N n), φ n j t • b j;
        let vt := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (N n), deriv (φ n j) t • b j;
        let vtt := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (N n), deriv (deriv (φ n j)) t • b j;
        let vw := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (N n),
          ((freq e j : ℂ) * φ n j t) • b j;
        let vtw := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (N n),
          ((freq e j : ℂ) * deriv (φ n j) t) • b j;
        let vww := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (N n),
          (((freq e j : ℂ)^2) * φ n j t) • b j;
        (∀ n t, (v0 n t,vww n t) ∈ TB.graph) ∧
        (∀ n, MemLp (v0 n) 2 dt ∧ MemLp (vt n) 2 dt ∧ MemLp (vtt n) 2 dt ∧
          MemLp (vw n) 2 dt ∧ MemLp (vtw n) 2 dt ∧ MemLp (vww n) 2 dt) ∧
        Tendsto (fun n => eLpNorm (fun t => v0 n t - u0 t) 2 dt) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun t => vt n t - ut t) 2 dt) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun t => vtt n t - utt t) 2 dt) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun t => vw n t - uw t) 2 dt) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun t => vtw n t - utw t) 2 dt) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun t => vww n t - uww t) 2 dt) atTop (𝓝 0) := by
  classical
  intro V _ _ _ b freq e TB hTB hfreq dt L F q τ ang
  intro T0 Tt Ttt Tw Ttw Tww h0 ht htt hw htw hww U χ hU hχ hbχ hχU hcχ f u0 ut utt uw utw uww
  have hDens := assembledSource_dense b (freq e)
  obtain ⟨fn,hfn,hlim⟩ := mem_closure_iff_seq_limit.mp (hDens f)
  choose p hp using hfn
  let N (n : ℕ) := (p n).1
  let s (n j : ℕ) : STime := ((p n).2 j).val
  let φ (n j : ℕ) (t : ℝ) := χ t • s n j t
  have hSrc (n : ℕ) : assembledSource b (freq e) (N n,(p n).2) = fn n := hp n
  have hNormal (t : ℝ) (j : ℕ) : q (t,j) = scalarAngleWeight (freq e j) t := rfl
  have hWeight (t : ℝ) (j : ℕ) : (scalarAngleWeight (freq e j) t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scalar_weight_pos (freq e j) t).ne'
  have hT0 (n : ℕ) : T0 (fn n) = assemble b (N n) (fun j => (s n j).toLp 2) := by
    rw [← hSrc n]
    refine symbol_on_sources b freq e T0 (fun a => (q a : ℂ)⁻¹) h0 _ _ _ ?_
    intro j t
    rw [hNormal,inv_mul_cancel₀ (hWeight t j),one_mul]
  have hTt (n : ℕ) : Tt (fn n) = assemble b (N n) (fun j => (D (s n j)).toLp 2) := by
    rw [← hSrc n]
    refine symbol_on_sources b freq e Tt (fun a => Complex.I * (τ a : ℂ) / (q a : ℂ))
      ht _ _ _ ?_
    intro j t
    rw [hNormal,cancel_complex_weight _ _ (hWeight t j),fourier_D] <;> rfl
  have hTtt (n : ℕ) : Ttt (fn n) = assemble b (N n) (fun j => (D (D (s n j))).toLp 2) := by
    rw [← hSrc n]
    refine symbol_on_sources b freq e Ttt (fun a => -((τ a : ℂ)^2) / (q a : ℂ))
      htt _ _ _ ?_
    intro j t
    rw [hNormal,cancel_complex_weight _ _ (hWeight t j),fourier_D,fourier_D]
    change Complex.I * (τ (t,j) : ℂ) * (Complex.I * (τ (t,j) : ℂ) * 𝓕 (s n j) t) = _
    calc
      _ = Complex.I^2 * ((τ (t,j) : ℂ)^2 * 𝓕 (s n j) t) := by ring
      _ = _ := by rw [Complex.I_sq,neg_one_mul,neg_mul]
  have hTw (n : ℕ) : Tw (fn n) =
      assemble b (N n) (fun j => ((freq e j : ℂ) • s n j).toLp 2) := by
    rw [← hSrc n]
    refine symbol_on_sources b freq e Tw (fun a => (ang a : ℂ) / (q a : ℂ)) hw _ _ _ ?_
    intro j t
    rw [hNormal,cancel_complex_weight _ _ (hWeight t j),fourier_schwartz_smul] <;> rfl
  have hTtw (n : ℕ) : Ttw (fn n) =
      assemble b (N n) (fun j => ((freq e j : ℂ) • D (s n j)).toLp 2) := by
    rw [← hSrc n]
    refine symbol_on_sources b freq e Ttw
      (fun a => Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) htw _ _ _ ?_
    intro j t
    rw [hNormal,cancel_complex_weight _ _ (hWeight t j),fourier_schwartz_smul,fourier_D]
    change (ang (t,j) : ℂ) * (Complex.I * (τ (t,j) : ℂ) * 𝓕 (s n j) t) = _
    ring
  have hTww (n : ℕ) : Tww (fn n) =
      assemble b (N n) (fun j => (((freq e j : ℂ)^2) • s n j).toLp 2) := by
    rw [← hSrc n]
    refine symbol_on_sources b freq e Tww (fun a => (ang a : ℂ)^2 / (q a : ℂ)) hww _ _ _ ?_
    intro j t
    rw [hNormal,cancel_complex_weight _ _ (hWeight t j),fourier_schwartz_smul] <;> rfl
  run_tac liftM (recordBoundary "ACTUAL_SIX_OPERATORS_ON_COMPACT_MODE_SOURCES")
  have hχD := smooth_deriv hχ
  have hχDD := smooth_deriv hχD
  obtain ⟨c₁,hc₁⟩ := hcχ.exists_bound_of_continuous hχD.continuous
  obtain ⟨c₂,hc₂⟩ := hcχ.deriv.exists_bound_of_continuous hχDD.continuous
  obtain ⟨M0,r0⟩ := bounded_time_multiplier (V := V) χ hχ.continuous 1 (fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hbχ t).1]
    exact (hbχ t).2)
  obtain ⟨M1,r1⟩ := bounded_time_multiplier (V := V) (deriv χ) hχD.continuous c₁ hc₁
  obtain ⟨M11,r11⟩ := bounded_time_multiplier (V := V) (fun t => 2*deriv χ t)
    (continuous_const.mul hχD.continuous) (2*c₁) (fun t => by
      rw [norm_mul,Real.norm_eq_abs (2 : ℝ),abs_two]
      exact mul_le_mul_of_nonneg_left (hc₁ t) (by norm_num))
  obtain ⟨M2,r2⟩ := bounded_time_multiplier (V := V) (deriv (deriv χ)) hχDD.continuous c₂ hc₂
  let Z0 (g : L) := M0 (T0 g)
  let Zt (g : L) := M0 (Tt g) + M1 (T0 g)
  let Ztt (g : L) := M0 (Ttt g) + M11 (Tt g) + M2 (T0 g)
  let Zw (g : L) := M0 (Tw g)
  let Ztw (g : L) := M0 (Ttw g) + M1 (Tw g)
  let Zww (g : L) := M0 (Tww g)
  have hL0 : Tendsto (fun n => Z0 (fn n)) atTop (𝓝 (Z0 f)) := by
    have h : Continuous Z0 := by unfold Z0; fun_prop
    exact (h.tendsto f).comp hlim
  have hLt : Tendsto (fun n => Zt (fn n)) atTop (𝓝 (Zt f)) := by
    have h : Continuous Zt := by unfold Zt; fun_prop
    exact (h.tendsto f).comp hlim
  have hLtt : Tendsto (fun n => Ztt (fn n)) atTop (𝓝 (Ztt f)) := by
    have h : Continuous Ztt := by unfold Ztt; fun_prop
    exact (h.tendsto f).comp hlim
  have hLw : Tendsto (fun n => Zw (fn n)) atTop (𝓝 (Zw f)) := by
    have h : Continuous Zw := by unfold Zw; fun_prop
    exact (h.tendsto f).comp hlim
  have hLtw : Tendsto (fun n => Ztw (fn n)) atTop (𝓝 (Ztw f)) := by
    have h : Continuous Ztw := by unfold Ztw; fun_prop
    exact (h.tendsto f).comp hlim
  have hLww : Tendsto (fun n => Zww (fn n)) atTop (𝓝 (Zww f)) := by
    have h : Continuous Zww := by unfold Zww; fun_prop
    exact (h.tendsto f).comp hlim
  have hRead0 (g : L) := r0 (T0 g)
  have hReadt (g : L) :=
    (Lp.coeFn_add (M0 (Tt g)) (M1 (T0 g))).trans ((r0 (Tt g)).add (r1 (T0 g)))
  have hReadtt (g : L) :=
    (Lp.coeFn_add (M0 (Ttt g)+M11 (Tt g)) (M2 (T0 g))).trans
      (((Lp.coeFn_add (M0 (Ttt g)) (M11 (Tt g))).trans
        ((r0 (Ttt g)).add (r11 (Tt g)))).add (r2 (T0 g)))
  have hReadw (g : L) := r0 (Tw g)
  have hReadtw (g : L) :=
    (Lp.coeFn_add (M0 (Ttw g)) (M1 (Tw g))).trans ((r0 (Ttw g)).add (r1 (Tw g)))
  have hReadww (g : L) := r0 (Tww g)
  have hφ0 (n j : ℕ) (t : ℝ) : φ n j t = (χ t : ℂ) * s n j t := Complex.real_smul
  have hφ1 (n j : ℕ) (t : ℝ) :
      deriv (φ n j) t = (χ t : ℂ) * D (s n j) t + ((deriv χ t : ℝ) : ℂ) * s n j t := by
    rw [show deriv (φ n j) t = deriv (fun x => χ x • s n j x) t from rfl,
      deriv_cutoff_smul hχ ((s n j).smooth ⊤)] <;> rfl
  have hφ2 (n j : ℕ) (t : ℝ) :
      deriv (deriv (φ n j)) t = (χ t : ℂ) * D (D (s n j)) t +
        ((2 * deriv χ t : ℝ) : ℂ) * D (s n j) t + ((deriv (deriv χ) t : ℝ) : ℂ) * s n j t := by
    rw [show deriv (deriv (φ n j)) t = deriv (deriv (fun x => χ x • s n j x)) t from rfl,
      deriv2_cutoff_smul hχ ((s n j).smooth ⊤)] <;> rfl
  refine ⟨N,φ,?_,?_⟩
  · intro n j _
    have hCompact : HasCompactSupport (φ n j) := by
      change HasCompactSupport (χ • ((s n j) : ℝ → ℂ))
      exact HasCompactSupport.smul_left (f := χ) ((p n).2 j).property
    refine ⟨hχ.smul ((s n j).smooth ⊤), hCompact,?_⟩
    change tsupport (χ • ((s n j) : ℝ → ℂ)) ⊆ U
    have hSupport : tsupport (χ • ((s n j) : ℝ → ℂ)) ⊆ tsupport χ :=
      tsupport_smul_subset_left χ ((s n j) : ℝ → ℂ)
    exact hSupport.trans hχU
  intro v0 vt vtt vw vtw vww
  have hsub0 (n : ℕ) : (fun t => Z0 (fn n) t) =ᵐ[volume] v0 n := by
    have hS := assemble_schwartz_read b (N n) (s n)
    rw [← hT0] at hS
    filter_upwards [hRead0 (fn n),hS] with t hZ hs
    change Z0 (fn n) t = _ at hZ
    rw [hZ,hs]
    simp only [v0,hφ0,Finset.smul_sum,smul_smul]
  have hsubt (n : ℕ) : (fun t => Zt (fn n) t) =ᵐ[volume] vt n := by
    have hS := assemble_schwartz_read b (N n) (s n)
    have hSt := assemble_schwartz_read b (N n) (fun j => D (s n j))
    rw [← hT0] at hS
    rw [← hTt] at hSt
    filter_upwards [hReadt (fn n),hS,hSt] with t hZ hs hst
    change Zt (fn n) t = _ at hZ
    rw [hZ]
    simp only [Pi.add_apply,hs,hst,vt,hφ1,Finset.smul_sum,smul_smul,add_smul,Finset.sum_add_distrib]
  have hsubtt (n : ℕ) : (fun t => Ztt (fn n) t) =ᵐ[volume] vtt n := by
    have hS := assemble_schwartz_read b (N n) (s n)
    have hSt := assemble_schwartz_read b (N n) (fun j => D (s n j))
    have hStt := assemble_schwartz_read b (N n) (fun j => D (D (s n j)))
    rw [← hT0] at hS
    rw [← hTt] at hSt
    rw [← hTtt] at hStt
    filter_upwards [hReadtt (fn n),hS,hSt,hStt] with t hZ hs hst hstt
    change Ztt (fn n) t = _ at hZ
    rw [hZ]
    simp only [Pi.add_apply,hs,hst,hstt,vtt,hφ2,Finset.smul_sum,smul_smul,add_smul,Finset.sum_add_distrib]
  have hsubw (n : ℕ) : (fun t => Zw (fn n) t) =ᵐ[volume] vw n := by
    have hS := assemble_schwartz_read b (N n) (fun j => (freq e j : ℂ) • s n j)
    rw [← hTw] at hS
    filter_upwards [hReadw (fn n),hS] with t hZ hs
    change Zw (fn n) t = _ at hZ
    rw [hZ,hs]
    simp only [vw,hφ0,Finset.smul_sum,smul_smul,smul_apply,smul_eq_mul,mul_left_comm]
  have hsubtw (n : ℕ) : (fun t => Ztw (fn n) t) =ᵐ[volume] vtw n := by
    have hS := assemble_schwartz_read b (N n) (fun j => (freq e j : ℂ) • s n j)
    have hSt := assemble_schwartz_read b (N n) (fun j => (freq e j : ℂ) • D (s n j))
    rw [← hTw] at hS
    rw [← hTtw] at hSt
    filter_upwards [hReadtw (fn n),hS,hSt] with t hZ hs hst
    change Ztw (fn n) t = _ at hZ
    rw [hZ]
    simp only [Pi.add_apply,hs,hst,vtw,hφ1,Finset.smul_sum,smul_smul,smul_apply,
      smul_eq_mul,mul_add,add_smul,Finset.sum_add_distrib,mul_left_comm]
  have hsubww (n : ℕ) : (fun t => Zww (fn n) t) =ᵐ[volume] vww n := by
    have hS := assemble_schwartz_read b (N n) (fun j => ((freq e j : ℂ)^2) • s n j)
    rw [← hTww] at hS
    filter_upwards [hReadww (fn n),hS] with t hZ hs
    change Zww (fn n) t = _ at hZ
    rw [hZ,hs]
    simp only [vww,hφ0,Finset.smul_sum,smul_smul,smul_apply,smul_eq_mul,mul_left_comm]
  obtain ⟨hm0,hl0⟩ := limit_of_represented_l2 hsub0 (g := u0) (hRead0 f) hL0
  obtain ⟨hmt,hlt⟩ := limit_of_represented_l2 hsubt (g := ut) (hReadt f) hLt
  obtain ⟨hmtt,hltt⟩ := limit_of_represented_l2 hsubtt (g := utt) (hReadtt f) hLtt
  obtain ⟨hmw,hlw⟩ := limit_of_represented_l2 hsubw (g := uw) (hReadw f) hLw
  obtain ⟨hmtw,hltw⟩ := limit_of_represented_l2 hsubtw (g := utw) (hReadtw f) hLtw
  obtain ⟨hmww,hlww⟩ := limit_of_represented_l2 hsubww (g := uww) (hReadww f) hLww
  refine ⟨?_,fun n => ⟨hm0 n,hmt n,hmtt n,hmw n,hmtw n,hmww n⟩,hl0,hlt,hltt,hlw,hltw,hlww⟩
  intro n t
  apply (hTB _ _).2
  intro j
  change b.repr (∑ i ∈ Finset.range (N n), (((freq e i : ℂ)^2) * φ n i t) • b i) j =
    ((freq e j : ℂ)^2) * b.repr (∑ i ∈ Finset.range (N n), φ n i t • b i) j
  simp only [coefficient_of_finite_sum]
  split <;> simp_all

run_cmd recordBoundary "ALL_SIX_ACTUAL_CUTOFF_GRAPH_LIMITS"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasActualSmoothFiniteModeCutoffApproximants
