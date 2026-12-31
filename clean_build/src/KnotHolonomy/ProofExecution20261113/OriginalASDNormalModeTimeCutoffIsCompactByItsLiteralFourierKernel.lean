import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalModeTimeCutoffIsCompactByItsLiteralFourierKernel

open Function _root_.Topology
open scoped FourierTransform SchwartzMap ComplexConjugate NNReal
open KnotHolonomy.Dots.Development.FixedConeFamilyBridge

private abbrev TimeL2 := Lp (α := ℝ) ℂ 2 (volume : Measure ℝ)

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1133:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_020c0b3773dd_B1133_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def inversePhase (t ξ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)

private theorem exp_I_difference_bound (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a-b| := by
  have hab : (a : ℂ) * Complex.I = (b : ℂ) * Complex.I + ((a-b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hab, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    mul_comm (((a-b : ℝ) : ℂ)) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  calc
    ‖2 * Real.sin ((a-b)/2)‖ = 2 * |Real.sin ((a-b)/2)| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    _ ≤ 2 * |(a-b)/2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |a-b| := by rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]; ring

private theorem norm_inversePhase (t ξ : ℝ) : ‖inversePhase t ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem inversePhase_difference_bound (t ξ η : ℝ) :
    ‖inversePhase t ξ - inversePhase t η‖ ≤ (2 * Real.pi * |ξ-η|) * |t| := by
  unfold inversePhase
  refine (exp_I_difference_bound _ _).trans_eq ?_
  rw [show 2 * Real.pi * t * ξ - 2 * Real.pi * t * η =
      (2 * Real.pi) * (ξ-η) * t by ring, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private theorem lp_norm_le_of_ae {f g : TimeL2}
    (h : ∀ᵐ t ∂(volume : Measure ℝ), ‖f t‖ ≤ ‖g t‖) : ‖f‖ ≤ ‖g‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
    (eLpNorm_mono_ae (Lp.memLp f).aestronglyMeasurable h)

private theorem cutoff_character_family (chi : ℝ → ℝ) (hχ : Continuous chi)
    (hχc : HasCompactSupport chi) :
    ∃ Ψ : ℝ → TimeL2, Continuous Ψ ∧
      (∀ ξ : ℝ, (fun t => Ψ ξ t) =ᵐ[(volume : Measure ℝ)]
        fun t => (chi t : ℂ) * inversePhase t ξ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖Ψ ξ‖ ≤ C := by
  let c : ℝ → ℂ := fun t => (chi t : ℂ)
  have hc : Continuous c := Complex.continuous_ofReal.comp hχ
  have hcS : HasCompactSupport c := hχc.comp_left Complex.ofReal_zero
  have hcLp : MemLp c 2 (volume : Measure ℝ) :=
    hc.memLp_of_hasCompactSupport hcS
  let ct : ℝ → ℂ := fun t => c t * (t : ℂ)
  have hct : Continuous ct := hc.mul Complex.continuous_ofReal
  have hctS : HasCompactSupport ct := hcS.mul_right
  have hctLp : MemLp ct 2 (volume : Measure ℝ) :=
    hct.memLp_of_hasCompactSupport hctS
  have hm (ξ : ℝ) : MemLp (fun t => c t * inversePhase t ξ) 2 (volume : Measure ℝ) := by
    have hp : Continuous (fun t => inversePhase t ξ) := by
      unfold inversePhase
      fun_prop
    refine hcLp.mono (hc.mul hp).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_mul,norm_inversePhase,mul_one]
  let Ψ (ξ : ℝ) : TimeL2 := (hm ξ).toLp _
  have hΨ (ξ : ℝ) : (fun t => Ψ ξ t) =ᵐ[(volume : Measure ℝ)]
      fun t => c t * inversePhase t ξ := (hm ξ).coeFn_toLp
  have hBound (ξ : ℝ) : ‖Ψ ξ‖ ≤ ‖hcLp.toLp c‖ := by
    apply lp_norm_le_of_ae
    filter_upwards [hΨ ξ, hcLp.coeFn_toLp] with t h1 h2
    rw [h1,h2,norm_mul,norm_inversePhase,mul_one]
  refine ⟨Ψ,?_,hΨ,‖hcLp.toLp c‖,norm_nonneg _,hBound⟩
  let W : TimeL2 := hctLp.toLp ct
  let K : ℝ≥0 := ⟨2 * Real.pi * ‖W‖, by positivity⟩
  apply LipschitzWith.continuous (K := K)
  refine lipschitzWith_iff_dist_le_mul.mpr fun ξ η => ?_
  let d : ℝ := 2 * Real.pi * |ξ-η|
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hle : ‖Ψ ξ - Ψ η‖ ≤ ‖d • W‖ := by
    apply lp_norm_le_of_ae
    filter_upwards [Lp.coeFn_sub (Ψ ξ) (Ψ η), hΨ ξ, hΨ η,
      Lp.coeFn_smul d W, hctLp.coeFn_toLp] with t hSub hξ hη hSmul hW
    simp only [Pi.sub_apply] at hSub
    simp only [Pi.smul_apply] at hSmul
    change W t = ct t at hW
    rw [hSub,hξ,hη,hSmul,hW,← mul_sub,norm_mul,norm_smul,Real.norm_of_nonneg hd]
    calc
      ‖c t‖ * ‖inversePhase t ξ - inversePhase t η‖ ≤ ‖c t‖ * (d * |t|) :=
        mul_le_mul_of_nonneg_left (inversePhase_difference_bound t ξ η) (norm_nonneg _)
      _ = d * ‖ct t‖ := by simp only [ct,norm_mul,Complex.norm_real,Real.norm_eq_abs]; ring
  rw [dist_eq_norm, Real.dist_eq]
  calc
    ‖Ψ ξ - Ψ η‖ ≤ ‖d • W‖ := hle
    _ = (K : ℝ) * |ξ-η| := by
      rw [norm_smul,Real.norm_of_nonneg hd]
      change d * ‖W‖ = (2 * Real.pi * ‖W‖) * |ξ-η|
      dsimp [d]
      ring

run_cmd recordBoundary "ACTUAL_CUTOFF_PHASES_CONTINUOUS_IN_L2"

theorem both_actual_modal_time_weights_are_square_integrable :
∀ (omega : ℝ),
  let tau := fun xi : ℝ => (2 * Real.pi) * xi;
  let q : ℝ → ℝ := fun xi => 1 + (tau xi)^2 + omega^2;
  MemLp (fun xi => ((q xi : ℂ))⁻¹) 2 (volume : Measure ℝ) ∧
  MemLp (fun xi => (Complex.I * (tau xi : ℂ)) / (q xi : ℂ)) 2 (volume : Measure ℝ)
:= by

  intro omega tau q
  let m0 : ℝ → ℂ := fun xi => ((q xi : ℂ))⁻¹
  let m1 : ℝ → ℂ := fun xi => (Complex.I * (tau xi : ℂ)) / (q xi : ℂ)
  have hq (x : ℝ) : 0 < q x := by dsimp [q]; positivity
  have hLow (x : ℝ) : 1 + (tau x)^2 ≤ q x := by dsimp [q]; linarith [sq_nonneg omega]
  have hnz (x : ℝ) : (q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq x).ne'
  have hτc : Continuous tau := by dsimp [tau]; fun_prop
  have hqc : Continuous q := by
    exact (continuous_const.add (hτc.pow 2)).add continuous_const
  have hqC : Continuous (fun x => (q x : ℂ)) := Complex.continuous_ofReal.comp hqc
  have hm0 : Continuous m0 := hqC.inv₀ hnz
  have hm1 : Continuous m1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hτc)).div hqC hnz
  have hMajorant : Integrable (fun x => (1+(tau x)^2)⁻¹) (volume : Measure ℝ) :=
    integrable_inv_one_add_mul_sq (by positivity : (2 * Real.pi) > 0).ne'
  have hBound (x : ℝ) : (q x)⁻¹ ≤ (1+(tau x)^2)⁻¹ :=
    inv_anti₀ (by positivity) (hLow x)
  have h0bound (x : ℝ) : ‖m0 x‖ ^ 2 ≤ (1+(tau x)^2)⁻¹ := by
    rw [show ‖m0 x‖ = (q x)⁻¹ by
      simp only [m0,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hq x).le]]
    have hi : (q x)⁻¹ ≤ 1 := by
      calc
        (q x)⁻¹ ≤ (1+(tau x)^2)⁻¹ := hBound x
        _ ≤ (1 : ℝ)⁻¹ := inv_anti₀ zero_lt_one (by linarith [sq_nonneg (tau x)])
        _ = 1 := inv_one
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (hq x).le)).trans
      (by rw [mul_one]; exact hBound x)
  have h1bound (x : ℝ) : ‖m1 x‖ ^ 2 ≤ (1+(tau x)^2)⁻¹ := by
    rw [show ‖m1 x‖ = |tau x| / q x by
      simp only [m1,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hq x).le]]
    rw [div_pow,sq_abs]
    calc
      (tau x)^2 / (q x)^2 ≤ q x / (q x)^2 :=
        div_le_div_of_nonneg_right (by linarith [hLow x]) (sq_nonneg _)
      _ = (q x)⁻¹ := by field_simp [(hq x).ne']
      _ ≤ _ := hBound x
  exact ⟨(memLp_two_iff_integrable_sq_norm hm0.aestronglyMeasurable).2
      (hMajorant.mono' (hm0.norm.pow 2).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h0bound x)),
    (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).2
      (hMajorant.mono' (hm1.norm.pow 2).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h1bound x))⟩

run_cmd recordBoundary "BOTH_LITERAL_MODAL_WEIGHTS_CHECKED"

private theorem inner_cutoff_phase_fourier
    (chi : ℝ → ℝ) (Ψ : TimeL2) (ξ : ℝ)
    (hΨ : (fun t => Ψ t) =ᵐ[(volume : Measure ℝ)] fun t => (chi t : ℂ) * inversePhase t ξ)
    (g h : 𝓢(ℝ, ℂ)) (hh : ∀ t : ℝ, h t = (chi t : ℂ) * g t) :
    inner ℂ (g.toLp 2) Ψ = conj ((𝓕 h) ξ) := by
  rw [L2.inner_def]
  have hFourier : (𝓕 h) ξ =
      ∫ t : ℝ, Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) * h t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    rfl
  rw [hFourier, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 (volume : Measure ℝ), hΨ] with t hg hp
  rw [hg,hp,hh,RCLike.inner_apply,map_mul,← Complex.exp_conj,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal]
  unfold inversePhase
  have hSign : (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * -Complex.I) =
      (((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hSign]
  change ((chi t : ℂ) * Complex.exp (((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)) *
      conj (g t) = _
  ring

private theorem real_cutoff_moves_to_first_test
    (chi : ℝ → ℝ) (cutoff : TimeL2 →L[ℂ] TimeL2)
    (hCutoff : ∀ x : TimeL2, (fun t => cutoff x t) =ᵐ[(volume : Measure ℝ)]
      fun t => (chi t : ℂ) * x t)
    (g h : 𝓢(ℝ, ℂ)) (hh : ∀ t : ℝ, h t = (chi t : ℂ) * g t) (v : TimeL2) :
    inner ℂ (g.toLp 2) (cutoff v) = inner ℂ (h.toLp 2) v := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 (volume : Measure ℝ), h.coeFn_toLp 2 (volume : Measure ℝ),
    hCutoff v] with t hg hh' hv
  rw [hg,hh',hv,hh,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

run_cmd recordBoundary "LITERAL_SCHWARTZ_PAIRING_AND_FOURIER_SIGN"

theorem the_real_time_cutoff_of_an_actual_square_integrable_fourier_multiplier_is_compact :
let L := Lp (α := ℝ) ℂ 2 (volume : Measure ℝ);
let F := Lp.fourierTransformₗᵢ ℝ ℂ;
∀ (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi →
  ∀ (m : ℝ → ℂ), MemLp m 2 (volume : Measure ℝ) →
  ∀ (cutoff multiplier : L →L[ℂ] L),
    (∀ x : L, (fun t => cutoff x t) =ᵐ[(volume : Measure ℝ)]
      fun t => (chi t : ℂ) * x t) →
    (∀ x : L, (fun t => multiplier x t) =ᵐ[(volume : Measure ℝ)]
      fun t => m t * x t) →
    IsCompactOperator (cutoff.comp (F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp multiplier))
:= by

  intro L F chi hChi hChiCompact m hm cutoff multiplier hCutoff hMultiplier
  obtain ⟨Ψ,hΨContinuous,hΨValue,C,hC,hΨBound⟩ :=
    cutoff_character_family chi hChi.continuous hChiCompact
  let rank : TimeL2 →L[ℂ] ℂ →L[ℂ] TimeL2 :=
    ContinuousLinearMap.smulRightL ℂ ℂ TimeL2 (ContinuousLinearMap.id ℂ ℂ)
  let K (ξ : ℝ) : ℂ →L[ℝ] TimeL2 := (rank (m ξ • Ψ ξ)).restrictScalars ℝ
  have hKValue (ξ : ℝ) (a : ℂ) : K ξ a = (m ξ * a) • Ψ ξ := by
    change a • (m ξ • Ψ ξ) = (m ξ * a) • Ψ ξ
    rw [smul_smul,mul_comm a]
  have hKMeas : AEStronglyMeasurable K (volume : Measure ℝ) := by
    have hRank : Continuous (fun v : TimeL2 => (rank v).restrictScalars ℝ) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ ℂ TimeL2 ℝ ℝ).continuous.comp rank.continuous
    exact hRank.comp_aestronglyMeasurable
      (hm.aestronglyMeasurable.smul hΨContinuous.aestronglyMeasurable)
  have hKBound (ξ : ℝ) : ‖K ξ‖ ≤ C * ‖m ξ‖ := by
    refine (K ξ).opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun a => ?_
    rw [hKValue,norm_smul,norm_mul]
    calc
      ‖m ξ‖ * ‖a‖ * ‖Ψ ξ‖ ≤ ‖m ξ‖ * ‖a‖ * C :=
        mul_le_mul_of_nonneg_left (hΨBound ξ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * ‖m ξ‖ * ‖a‖ := by ring
  have hK : MemLp K 2 (volume : Measure ℝ) := hm.of_le_mul hKMeas (.of_forall hKBound)
  let k := hK.toLp K
  let P := l2OperatorKernel (volume : Measure ℝ) k
  have hPCompact : IsCompactOperator P := l2OperatorKernel_isCompact (volume : Measure ℝ) k
  let T := cutoff.comp (F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp multiplier)
  have hTest (f : TimeL2) (g : 𝓢(ℝ, ℂ)) : inner ℂ (g.toLp 2) (P f) =
      inner ℂ (g.toLp 2) (T f) := by
    let c : ℝ → ℂ := fun t => (chi t : ℂ)
    have hCS : HasCompactSupport (fun t => c t * g t) :=
      (hChiCompact.comp_left Complex.ofReal_zero).mul_right
    have hSmooth : ContDiff ℝ ∞ (fun t => c t * g t) :=
      (Complex.ofRealCLM.contDiff.comp hChi).mul (g.smooth ⊤)
    let h : 𝓢(ℝ, ℂ) := hCS.toSchwartzMap hSmooth
    have hh (t : ℝ) : h t = (chi t : ℂ) * g t := rfl
    have hFh : F (h.toLp 2) = (𝓕 h).toLp 2 := SchwartzMap.toLp_fourier_eq h
    have hFreq : (fun ξ => F (h.toLp 2) ξ) =ᵐ[(volume : Measure ℝ)] (𝓕 h : 𝓢(ℝ, ℂ)) := by
      rw [hFh]
      exact (𝓕 h).coeFn_toLp 2 (volume : Measure ℝ)
    have hIntegrable : Integrable (fun ξ => k ξ (f ξ)) (volume : Measure ℝ) :=
      memLp_one_iff_integrable.mp
        ((ContinuousLinearMap.id ℝ (ℂ →L[ℝ] TimeL2)).memLp_of_bilin 1
          (Lp.memLp k) (Lp.memLp f))
    have hPair : inner ℂ (g.toLp 2) (P f) =
        ∫ ξ : ℝ, inner ℂ (g.toLp 2) (K ξ (f ξ)) := by
      change inner ℂ (g.toLp 2) (l2OperatorKernel (volume : Measure ℝ) k f) = _
      rw [l2OperatorKernel_apply]
      calc
        _ = ∫ ξ : ℝ, inner ℂ (g.toLp 2) (k ξ (f ξ)) :=
          ((innerSL ℂ (g.toLp 2)).integral_comp_comm hIntegrable).symm
        _ = _ := integral_congr_ae (hK.coeFn_toLp.mono fun ξ hξ => by
          change k ξ = K ξ at hξ
          change inner ℂ (g.toLp 2) (k ξ (f ξ)) = inner ℂ (g.toLp 2) (K ξ (f ξ))
          rw [hξ])
    calc
      inner ℂ (g.toLp 2) (P f) = ∫ ξ : ℝ, inner ℂ (g.toLp 2) (K ξ (f ξ)) := hPair
      _ = inner ℂ (F (h.toLp 2)) (multiplier f) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hFreq,hMultiplier f] with ξ hξ hM
        rw [hKValue,inner_smul_right,inner_cutoff_phase_fourier chi (Ψ ξ) ξ (hΨValue ξ) g h hh,
          hξ,hM,RCLike.inner_apply]
      _ = inner ℂ (F (h.toLp 2)) (F (F.symm (multiplier f))) := by rw [F.apply_symm_apply]
      _ = inner ℂ (h.toLp 2) (F.symm (multiplier f)) := F.inner_map_map _ _
      _ = inner ℂ (g.toLp 2) (T f) :=
        (real_cutoff_moves_to_first_test chi cutoff hCutoff g h hh (F.symm (multiplier f))).symm
  have hDense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hEq : (P : TimeL2 → TimeL2) = (T : TimeL2 → TimeL2) := by
    funext f
    apply ext_inner_left ℂ
    intro g
    let p (v : TimeL2) : Prop := inner ℂ v (P f) = inner ℂ v (T f)
    have hp : IsClosed {v : TimeL2 | p v} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    exact hDense.induction_on (p := p) g hp
      (fun a => by simpa only [p,SchwartzMap.toLpCLM_apply] using hTest f a)
  exact hEq ▸ hPCompact

run_cmd recordBoundary "ACTUAL_FOURIER_COMPACTNESS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalModeTimeCutoffIsCompactByItsLiteralFourierKernel
