import KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphLocalizesOnItsExactEndSquareStripPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphCommutesWithItsActualTimeTranslation

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDExhaustedEndStripsGiveTheirExactGlobalCutoffGraph

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1340:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c7cbe4cfccc5_B1340_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev endCut (t : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))

private abbrev wideStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 3 / 2))

private abbrev cutPower (p : Fin 2) (t : ℝ) : ℝ :=
  endCut t ^ (p.val + 1)

private abbrev strip (m : ℕ) (t : ℝ) : ℝ :=
  wideStep (t - m) - wideStep (t - (m + 1 : ℕ))

private abbrev stripCut (p : Fin 2) (m : ℕ) (t : ℝ) : ℝ :=
  cutPower p t * strip m t

private abbrev openStrip (m : ℕ) : Set ℝ :=
  Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m)

private abbrev closedStrip (m : ℕ) : Set ℝ :=
  Icc ((3 / 2 : ℝ) + m) (3 + m)

private def order (f : ℝ → ℝ) (j : Fin 3) : ℝ → ℝ :=
  match j.val with
  | 0 => f
  | 1 => deriv f
  | _ => deriv (deriv f)

private theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (contDiff_succ_iff_deriv.mp (by simpa using hf)).2.2

private theorem cutoff_smooth (p : Fin 2) : ContDiff ℝ ∞ (cutPower p) := by
  have hshift : ContDiff ℝ ∞ (fun t : ℝ => t - 2) := contDiff_id.sub contDiff_const
  have hcut : ContDiff ℝ ∞ endCut :=
    Real.contDiff_sin.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp hshift))
  exact hcut.pow _

private theorem profile_zero (p : Fin 2) {t : ℝ} (ht : t ≤ 2) : cutPower p t = 0 := by
  simp [cutPower,endCut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]

private theorem profile_one (p : Fin 2) {t : ℝ} (ht : 3 ≤ t) : cutPower p t = 1 := by
  simp [cutPower,endCut,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 2)]

private theorem step_zero {t : ℝ} (ht : t ≤ 3/2) : wideStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_one {t : ℝ} (ht : 2 ≤ t) : wideStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem profile_const_left (p : Fin 2) {t : ℝ} (ht : t < 2) :
    cutPower p =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact profile_zero p (le_of_lt hs)

private theorem profile_const_right (p : Fin 2) {t : ℝ} (ht : 3 < t) :
    cutPower p =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact profile_one p (le_of_lt hs)

private theorem second_deriv_of_const_germ {f : ℝ → ℝ} {t c : ℝ}
    (h : f =ᶠ[𝓝 t] (fun _ => c)) : deriv (deriv f) t = 0 := by
  have hZero : deriv (fun _ : ℝ => c) = (fun _ => (0 : ℝ)) :=
    funext fun s => deriv_const s c
  have hSecond := h.deriv.deriv_eq
  rwa [hZero,deriv_const] at hSecond

private theorem cutoff_jets_zero_left (p : Fin 2) {t : ℝ} (ht : t < 2) :
    cutPower p t = 0 ∧ deriv (cutPower p) t = 0 ∧ deriv (deriv (cutPower p)) t = 0 := by
  have h := profile_const_left p ht
  exact ⟨profile_zero p ht.le, h.deriv_eq.trans (deriv_const t 0),
    second_deriv_of_const_germ h⟩

private theorem cutoff_derivs_compact (p : Fin 2) :
    HasCompactSupport (deriv (cutPower p)) ∧
      HasCompactSupport (deriv (deriv (cutPower p))) := by
  have h (t : ℝ) (ht : t ∉ Icc (2 : ℝ) 3) :
      deriv (cutPower p) t = 0 ∧ deriv (deriv (cutPower p)) t = 0 := by
    by_cases hlow : t < 2
    · exact (cutoff_jets_zero_left p hlow).2
    · have hgt : 3 < t := lt_of_not_ge (fun hn => ht ⟨le_of_not_gt hlow,hn⟩)
      have he := profile_const_right p hgt
      exact ⟨he.deriv_eq.trans (deriv_const t 1), second_deriv_of_const_germ he⟩
  constructor
  · apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun t ht => by by_contra hn; exact ht (h t hn).1) isClosed_Icc
  · apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun t ht => by by_contra hn; exact ht (h t hn).2) isClosed_Icc

private theorem order_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (order f j) := by
  fin_cases j
  · exact hf
  · exact smooth_deriv hf
  · exact smooth_deriv (smooth_deriv hf)

private theorem order_finite_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (j : Fin 3) (t : ℝ) :
    order (fun x => ∑ i ∈ s, f i x) j t = ∑ i ∈ s, order (f i) j t := by
  have h1 : deriv (fun x => ∑ i ∈ s, f i x) =
      (fun x => ∑ i ∈ s, deriv (f i) x) := funext fun x =>
    deriv_fun_sum (fun i hi => ((hf i hi).differentiable (by simp)).differentiableAt)
  fin_cases j
  · rfl
  · exact congrFun h1 t
  · change deriv (deriv (fun x => ∑ i ∈ s, f i x)) t = ∑ i ∈ s, deriv (deriv (f i)) t
    rw [h1]
    exact deriv_fun_sum (fun i hi => ((smooth_deriv (hf i hi)).differentiable (by simp)).differentiableAt)

private theorem eventual_profile_telescopes
    (hTelescope : ∀ (n : ℕ) (t : ℝ),
      (∑ m ∈ Finset.range n, strip m t) = wideStep t - wideStep (t - n))
    (hSmooth : ∀ p m, ContDiff ℝ ∞ (stripCut p m))
    (p : Fin 2) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin 3,
      (∑ m ∈ Finset.range n, order (stripCut p m) j t) = order (cutPower p) j t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hne : (fun s => ∑ m ∈ Finset.range n, stripCut p m s) =ᶠ[𝓝 t] cutPower p := by
    filter_upwards [Iio_mem_nhds (show t < t + 1 by linarith)] with s hs
    change s < t + 1 at hs
    have hreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hzero : wideStep (s - n) = 0 := step_zero (by linarith)
    change (∑ m ∈ Finset.range n, cutPower p s * strip m s) = cutPower p s
    rw [← Finset.mul_sum,hTelescope,hzero,sub_zero]
    by_cases h : 2 ≤ s
    · rw [step_one h,mul_one]
    · rw [profile_zero p (le_of_not_ge h),zero_mul]
  intro j
  rw [← order_finite_sum _ _ (fun m _ => hSmooth p m)]
  fin_cases j
  · exact hne.self_of_nhds
  · exact hne.deriv_eq
  · exact hne.deriv.deriv_eq

private theorem finite_profile_bound
    (hClosed : ∀ m, closedStrip m ⊆ openStrip m)
    (hSupport : ∀ p m j, tsupport (order (stripCut p m) j) ⊆ closedStrip m)
    (hOverlap : ∀ (I : Finset ℕ) (t : ℝ), (I.filter (fun m => t ∈ openStrip m)).card ≤ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ p m j t, ‖order (stripCut p m) j t‖ ≤ C)
    (p : Fin 2) (j : Fin 3) (n : ℕ) (t : ℝ) :
    ‖∑ m ∈ Finset.range n, order (stripCut p m) j t‖ ≤ 2 * C := by
  classical
  let I := (Finset.range n).filter (fun m => t ∈ openStrip m)
  have hsum : (∑ m ∈ I, order (stripCut p m) j t) =
      ∑ m ∈ Finset.range n, order (stripCut p m) j t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hmi
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hmi (Finset.mem_filter.mpr ⟨hm,hClosed m (hSupport p m j h)⟩)
  rw [← hsum]
  refine (norm_sum_le I _).trans ?_
  calc
    _ ≤ ∑ _m ∈ I, C := Finset.sum_le_sum (fun m _ => hBound p m j t)
    _ = (I.card : ℝ) * C := by simp [nsmul_eq_mul]
    _ ≤ 2 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap (Finset.range n) t) hC

run_cmd recordBoundary "ORIGINAL_FINITE_STRIP_TELESCOPES_AND_OVERLAP_DOMINATION"

private abbrev Cylinder (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private theorem continuous_multiplier
 {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℝ → ℝ) (hc : Continuous c) (C : ℝ) (hbound : ∀ t, ‖c t‖ ≤ C) :
    ∃ M : Cylinder V →L[ℂ] Cylinder V,
      ∀ f : Cylinder V, (fun t : ℝ => M f t) =ᵐ[volume] fun t => (c t : ℂ) • f t := by
  have hCmeas : AEStronglyMeasurable (fun t : ℝ => (c t : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  have hLp (f : Cylinder V) : MemLp (fun t => (c t : ℂ) • f t) 2 volume :=
    (Lp.memLp f).of_le_mul (hCmeas.smul (Lp.memLp f).aestronglyMeasurable)
      (.of_forall fun t => by
        rw [norm_smul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _))
  let M : Cylinder V → Cylinder V := fun f => (hLp f).toLp _
  have hM (f : Cylinder V) :
      (fun t : ℝ => M f t) =ᵐ[volume] fun t => (c t : ℂ) • f t :=
    (hLp f).coeFn_toLp
  let map : Cylinder V →ₗ[ℂ] Cylinder V :=
    { toFun := M
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hM (f + g), hM f, hM g, Lp.coeFn_add f g,
          Lp.coeFn_add (M f) (M g)] with t hfg hf hg ha hb
        change M (f + g) t = (M f + M g) t
        rw [hfg, hb, Pi.add_apply, ha, Pi.add_apply, hf, hg, smul_add]
      map_smul' := fun z f => by
        apply Lp.ext
        filter_upwards [hM (z • f), hM f, Lp.coeFn_smul z f,
          Lp.coeFn_smul z (M f)] with t hzf hf ha hb
        change M (z • f) t = (z • M f) t
        rw [hzf, hb, Pi.smul_apply, ha, Pi.smul_apply, hf, smul_comm] }
  have hnorm (f : Cylinder V) : ‖map f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hM f] with t ht
    change ‖M f t‖ ≤ C * ‖f t‖
    rw [ht, norm_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)
  exact ⟨map.mkContinuous C hnorm, hM⟩


private def IsScalarMultiplier {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (g : ℝ → ℝ) (M : Cylinder V →L[ℂ] Cylinder V) : Prop :=
  ∀ f : Cylinder V, (fun t : ℝ => M f t) =ᵐ[(volume : Measure ℝ)]
    fun t => (g t : ℂ) • f t

private theorem finite_sum_lp_read {V : Type u} [NormedAddCommGroup V]
    {ι : Type*} (s : Finset ι) (x : ι → Cylinder V) :
    (fun t => (∑ m ∈ s, x m) t) =ᵐ[(volume : Measure ℝ)]
      fun t => ∑ m ∈ s, x m t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero V 2 (volume : Measure ℝ)] with t ht
    simpa only [Finset.sum_empty,Pi.zero_apply] using ht
  | @insert m s hm ih =>
    simp only [Finset.sum_insert hm]
    filter_upwards [Lp.coeFn_add (x m) (∑ i ∈ s, x i),ih] with t ht hs
    exact ht.trans (congrArg (fun v => x m t + v) hs)

private theorem finite_sum_multiplier_read {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : ℕ → ℝ → ℝ) (M : ℕ → Cylinder V →L[ℂ] Cylinder V)
    (hM : ∀ n, IsScalarMultiplier (a n) (M n)) (f : Cylinder V) (n : ℕ) :
    (fun t : ℝ => (∑ m ∈ Finset.range n, M m f) t) =ᵐ[(volume : Measure ℝ)]
      fun t => ((∑ m ∈ Finset.range n, a m t : ℝ) : ℂ) • f t := by
  filter_upwards [finite_sum_lp_read (Finset.range n) (fun m => M m f),
    ae_all_iff.mpr (fun i => hM i f)] with t ht h
  rw [ht]
  simp_rw [h]
  rw [Complex.ofReal_sum,Finset.sum_smul]

set_option linter.style.haveILetI false in
private theorem scalar_multiplier_limit {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : ℕ → ℝ → ℝ) (aLim : ℝ → ℝ)
    (ha : ∀ n, Continuous (a n)) (haLim : Continuous aLim)
    (M : ℕ → Cylinder V →L[ℂ] Cylinder V) (Mlim : Cylinder V →L[ℂ] Cylinder V)
    (hM : ∀ n, IsScalarMultiplier (a n) (M n)) (hMlim : IsScalarMultiplier aLim Mlim)
    (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ n t, ‖∑ m ∈ Finset.range n, a m t‖ ≤ C)
    (hBLim : ∀ t, ‖aLim t‖ ≤ C)
    (hPoint : ∀ t, ∀ᶠ n : ℕ in atTop, (∑ m ∈ Finset.range n, a m t) = aLim t)
    (f : Cylinder V) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, M m f) atTop (𝓝 (Mlim f)) := by
  let μ := (volume : Measure ℝ)
  let err (n : ℕ) (t : ℝ) : V :=
    ((∑ m ∈ Finset.range n, a m t : ℝ) : ℂ) • f t - (aLim t : ℂ) • f t
  let cap (t : ℝ) : V := ((2*C : ℝ) : ℂ) • f t
  have hF := Lp.memLp f
  have hCap : MemLp cap 2 μ := hF.const_smul (((2*C : ℝ) : ℂ))
  have hErr (n : ℕ) : AEStronglyMeasurable (err n) μ := by
    have hc : Continuous (fun t => ∑ m ∈ Finset.range n, a m t) :=
      continuous_finsetSum _ (fun m _ => ha m)
    exact ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.smul
      hF.aestronglyMeasurable).sub ((Complex.continuous_ofReal.comp haLim).aestronglyMeasurable.smul
        hF.aestronglyMeasurable)
  have hDom (n : ℕ) (t : ℝ) : ‖err n t‖ ≤ ‖cap t‖ := by
    dsimp only [err,cap]
    rw [← sub_smul,← Complex.ofReal_sub,norm_smul, norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two hC)]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    linarith [hB n t,hBLim t]
  have hInt : Tendsto (fun n => ∫⁻ t, ‖err n t‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have hf : (∫⁻ t, ‖cap t‖ₑ ^ (2 : ℝ) ∂μ) ≠ ⊤ :=
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hCap.eLpNorm_lt_top).ne
    have hMeas (n : ℕ) : AEMeasurable (fun t => ‖err n t‖ₑ ^ (2 : ℝ)) μ := by
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp
        continuous_enorm.measurable).comp_aemeasurable (hErr n).aemeasurable
    have hDom' (n : ℕ) : ∀ᵐ t ∂μ, ‖err n t‖ₑ ^ (2 : ℝ) ≤ ‖cap t‖ₑ ^ (2 : ℝ) :=
      .of_forall fun t => ENNReal.rpow_le_rpow
        (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hDom n t))
        (by norm_num)
    have hPoint' : ∀ᵐ t ∂μ, Tendsto (fun n => ‖err n t‖ₑ ^ (2 : ℝ)) atTop (𝓝 ((fun _ : ℝ => (0 : ℝ≥0∞)) t)) :=
      .of_forall fun t => tendsto_const_nhds.congr' (by
        filter_upwards [hPoint t] with n hn
        have hZero : err n t = 0 := by
          dsimp only [err]
          rw [hn,sub_self]
        simp only [hZero,enorm_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)])
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' (fun t => ‖cap t‖ₑ ^ (2 : ℝ)) hMeas hDom' hf hPoint'
  have hNorm : Tendsto (fun n => eLpNorm (err n) 2 μ) atTop (𝓝 0) := by
    have hRoot : Tendsto (fun n => (∫⁻ t, ‖err n t‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hInt
    refine hRoot.congr (fun n => ?_)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (hErr n), ENNReal.toReal_ofNat]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine hNorm.congr (fun n => ?_)
  exact eLpNorm_congr_ae ((finite_sum_multiplier_read a M hM f n).sub (hMlim f)).symm

run_cmd recordBoundary "ACTUAL_MULTIPLIER_FINITE_SUMS_CONVERGE_STRONGLY_IN_L2"
private abbrev ZeroBeforeCut {V : Type u} [NormedAddCommGroup V]
    (f : Cylinder V) : Prop :=
  ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t < 2 → f t = 0

private theorem zeroBeforeCut_add {V : Type u} [NormedAddCommGroup V]
    {f g : Cylinder V} (hf : ZeroBeforeCut f) (hg : ZeroBeforeCut g) :
    ZeroBeforeCut (f + g) := by
  filter_upwards [Lp.coeFn_add f g,hf,hg] with t ht hft hgt h
  rw [ht,Pi.add_apply,hft h,hgt h,add_zero]

private theorem zeroBeforeCut_sub {V : Type u} [NormedAddCommGroup V]
    {f g : Cylinder V} (hf : ZeroBeforeCut f) (hg : ZeroBeforeCut g) :
    ZeroBeforeCut (f - g) := by
  filter_upwards [Lp.coeFn_sub f g,hf,hg] with t ht hft hgt h
  rw [ht,Pi.sub_apply,hft h,hgt h,sub_zero]

private theorem zeroBeforeCut_smul {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) {f : Cylinder V} (hf : ZeroBeforeCut f) : ZeroBeforeCut (c • f) := by
  filter_upwards [Lp.coeFn_smul c f,hf] with t ht hft h
  rw [ht,Pi.smul_apply,hft h,smul_zero]

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_normal_end_strips_sum_to_their_actual_sine_cutoff_and_compact_commutators :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
       let tr := Real.smoothTransition;
       let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
       let step := fun t : ℝ => tr (2 * (t - 3 / 2));
       let bStrip := fun (m : ℕ) (t : ℝ) => step (t - m) - step (t - (m + 1 : ℕ));
       let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val + 1) * bStrip m t;
       let slab := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
        let chi := fun (power : Fin 2) (t : ℝ) => cut t ^ (power.val + 1);
        ∀ (M0 M1 M2 Gstrip : Fin 2 → ℕ → L →L[ℂ] L),
          (∀ p m f, (fun t : ℝ => M0 p m f t) =ᵐ[dt] fun t => (c p m t : ℂ) • f t) →
          (∀ p m f, (fun t : ℝ => M1 p m f t) =ᵐ[dt]
            fun t => ((deriv (c p m) t : ℝ) : ℂ) • f t) →
          (∀ p m f, (fun t : ℝ => M2 p m f t) =ᵐ[dt]
            fun t => ((deriv (deriv (c p m)) t : ℝ) : ℂ) • f t) →
          (∀ p m, Gstrip p m = M0 p m - (2 : ℂ) • (M1 p m).comp Tt - (M2 p m).comp T0) →
          (∀ p m,
            T0.comp (Gstrip p m) = (M0 p m).comp T0 ∧
            Tt.comp (Gstrip p m) = (M0 p m).comp Tt + (M1 p m).comp T0 ∧
            Ttt.comp (Gstrip p m) =
              (M0 p m).comp Ttt + (2 : ℂ) • (M1 p m).comp Tt + (M2 p m).comp T0 ∧
            Tww.comp (Gstrip p m) = (M0 p m).comp Tww ∧
            Bop.comp (Gstrip p m) = (M0 p m).comp Bop - (2 : ℂ) • (M1 p m).comp Tt -
              (M2 p m + ((2 * κ : ℝ) : ℂ) • M1 p m).comp T0 ∧
            Bo.comp (Gstrip p m) = (M0 p m).comp Bo - (2 : ℂ) • (M1 p m).comp Tt -
              (M2 p m - ((2 * κ : ℝ) : ℂ) • M1 p m).comp T0) →
          ∃ (C0 C1 C2 Gcut : Fin 2 → L →L[ℂ] L),
            (∀ p f, (fun t : ℝ => C0 p f t) =ᵐ[dt] fun t => (chi p t : ℂ) • f t) ∧
            (∀ p f, (fun t : ℝ => C1 p f t) =ᵐ[dt] fun t => ((deriv (chi p) t : ℝ) : ℂ) • f t) ∧
            (∀ p f, (fun t : ℝ => C2 p f t) =ᵐ[dt]
              fun t => ((deriv (deriv (chi p)) t : ℝ) : ℂ) • f t) ∧
            (∀ p, Gcut p = C0 p - (2 : ℂ) • (C1 p).comp Tt - (C2 p).comp T0) ∧
            (∀ p f, Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, Gstrip p m f) atTop (𝓝 (Gcut p f))) ∧
            (∀ p,
              T0.comp (Gcut p) = (C0 p).comp T0 ∧
              Tt.comp (Gcut p) = (C0 p).comp Tt + (C1 p).comp T0 ∧
              Ttt.comp (Gcut p) = (C0 p).comp Ttt + (2 : ℂ) • (C1 p).comp Tt + (C2 p).comp T0 ∧
              Tww.comp (Gcut p) = (C0 p).comp Tww ∧
              Bop.comp (Gcut p) = (C0 p).comp Bop - (2 : ℂ) • (C1 p).comp Tt -
                (C2 p + ((2 * κ : ℝ) : ℂ) • C1 p).comp T0 ∧
              Bo.comp (Gcut p) = (C0 p).comp Bo - (2 : ℂ) • (C1 p).comp Tt -
                (C2 p - ((2 * κ : ℝ) : ℂ) • C1 p).comp T0) ∧
            (∀ (p : Fin 2) (f : L), ∀ᵐ t : ℝ ∂dt,
              t < 2 → Gcut p f t = 0 ∧ T0 (Gcut p f) t = 0 ∧
                Bop (Gcut p f) t = 0 ∧ Bo (Gcut p f) t = 0) ∧
            ∀ p, IsCompactOperator ((C1 p).comp Tt) ∧
              IsCompactOperator ((C1 p).comp T0) ∧ IsCompactOperator ((C2 p).comp T0)
:= by
  classical
  intro V _ _ _ b freq e _TB _hTB _hFreq hFinite dt L F q τ ang
    δ T0 Tt Ttt Tww Bop hT0 hTt _hTtt _hTww _hBop κ Bo tr cut step bStrip c _slab chi
    M0 M1 M2 Gstrip hM0 hM1 hM2 hGin hGout
  obtain ⟨hInterval,_,hTel,_,hSupportRaw,_,hOverlap,⟨C,hC,hBoundRaw⟩,_,_⟩ :=
    OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{u}
  have hSmooth (p : Fin 2) (m : ℕ) : ContDiff ℝ ∞ (stripCut p m) := (hSupportRaw p m).1
  have hSupp (p : Fin 2) (m : ℕ) (j : Fin 3) :
      tsupport (order (stripCut p m) j) ⊆ closedStrip m := by
    fin_cases j
    · exact (hSupportRaw p m).2.1
    · exact (hSupportRaw p m).2.2.1
    · exact (hSupportRaw p m).2.2.2
  have hBraw (p : Fin 2) (m : ℕ) (j : Fin 3) (t : ℝ) :
      ‖order (stripCut p m) j t‖ ≤ C := by
    rw [Real.norm_eq_abs]
    fin_cases j
    · exact (hBoundRaw p m t).1
    · exact (hBoundRaw p m t).2.1
    · exact (hBoundRaw p m t).2.2
  have hBound := finite_profile_bound (fun m => (hInterval m).2.1) hSupp hOverlap C hC.le hBraw
  have hEventually := eventual_profile_telescopes hTel hSmooth
  have hLimBound (p : Fin 2) (j : Fin 3) (t : ℝ) : ‖order (cutPower p) j t‖ ≤ 2*C := by
    obtain ⟨n,hn⟩ := (hEventually p t).exists
    rw [← hn j]
    exact hBound p j n t
  have hGlobal (p : Fin 2) (j : Fin 3) :
      ∃ M : L →L[ℂ] L, IsScalarMultiplier (order (cutPower p) j) M :=
    continuous_multiplier _ (order_smooth (cutoff_smooth p) j).continuous (2*C) (hLimBound p j)
  choose M hM using hGlobal
  let C0 := fun p => M p (0 : Fin 3)
  let C1 := fun p => M p (1 : Fin 3)
  let C2 := fun p => M p (2 : Fin 3)
  let Gcut := fun p => C0 p - (2 : ℂ) • (C1 p).comp Tt - (C2 p).comp T0
  have hRead0 (p : Fin 2) : IsScalarMultiplier (chi p) (C0 p) := hM p 0
  have hRead1 (p : Fin 2) : IsScalarMultiplier (deriv (chi p)) (C1 p) := hM p 1
  have hRead2 (p : Fin 2) : IsScalarMultiplier (deriv (deriv (chi p))) (C2 p) := hM p 2
  have hConv (p : Fin 2) (j : Fin 3) (K : ℕ → L →L[ℂ] L)
      (hK : ∀ m, IsScalarMultiplier (order (stripCut p m) j) (K m)) (f : L) :
      Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, K m f) atTop (𝓝 (M p j f)) :=
    scalar_multiplier_limit (fun m => order (stripCut p m) j) (order (cutPower p) j)
      (fun m => (order_smooth (hSmooth p m) j).continuous)
      (order_smooth (cutoff_smooth p) j).continuous K (M p j) hK (hM p j)
      (2*C) (mul_nonneg zero_le_two hC.le) (hBound p j) (hLimBound p j)
      (fun t => (hEventually p t).mono (fun n hn => hn j)) f
  have hConv0 (p : Fin 2) (f : L) :
      Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, M0 p m f) atTop (𝓝 (C0 p f)) :=
    hConv p 0 (M0 p) (hM0 p) f
  have hConv1 (p : Fin 2) (f : L) :
      Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, M1 p m f) atTop (𝓝 (C1 p f)) :=
    hConv p 1 (M1 p) (hM1 p) f
  have hConv2 (p : Fin 2) (f : L) :
      Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, M2 p m f) atTop (𝓝 (C2 p f)) :=
    hConv p 2 (M2 p) (hM2 p) f
  let A (p : Fin 2) (f : L) (n : ℕ) := ∑ m ∈ Finset.range n, M0 p m f
  let B (p : Fin 2) (f : L) (n : ℕ) := ∑ m ∈ Finset.range n, M1 p m f
  let D (p : Fin 2) (f : L) (n : ℕ) := ∑ m ∈ Finset.range n, M2 p m f
  let G (p : Fin 2) (f : L) (n : ℕ) := ∑ m ∈ Finset.range n, Gstrip p m f
  have hStrong (p : Fin 2) (f : L) : Tendsto (G p f) atTop (𝓝 (Gcut p f)) := by
    have h := ((hConv0 p f).sub ((hConv1 p (Tt f)).const_smul (2 : ℂ))).sub
      (hConv2 p (T0 f))
    apply h.congr
    intro n
    change A p f n - (2 : ℂ) • B p (Tt f) n - D p (T0 f) n = G p f n
    dsimp only [A,B,D,G]
    simp_rw [hGin p]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply,Finset.sum_sub_distrib,Finset.smul_sum]
  run_tac liftM (recordBoundary "STRONG_L2_LIMIT_OF_THE_SAME_GSTRIP")

  have hLimit (p : Fin 2) (P : L →L[ℂ] L) (f y : L) (w : ℕ → L)
      (hW : Tendsto w atTop (𝓝 y)) (hEq : ∀ n, P (G p f n) = w n) :
      P (Gcut p f) = y :=
    tendsto_nhds_unique ((P.continuous.tendsto _).comp (hStrong p f))
      (hW.congr (fun n => (hEq n).symm))
  have hFirst (p : Fin 2) : T0.comp (Gcut p) = (C0 p).comp T0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply hLimit p T0 f (C0 p (T0 f)) (A p (T0 f)) (hConv0 p (T0 f))
    intro n
    simp only [G,A,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun H : L →L[ℂ] L => H f) (hGout p m).1
  have hTime (p : Fin 2) : Tt.comp (Gcut p) = (C0 p).comp Tt + (C1 p).comp T0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply hLimit p Tt f _ (fun n => A p (Tt f) n + B p (T0 f) n)
      ((hConv0 p (Tt f)).add (hConv1 p (T0 f)))
    intro n
    simp only [G,A,B,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun H : L →L[ℂ] L => H f) (hGout p m).2.1
  have hTimeTime (p : Fin 2) : Ttt.comp (Gcut p) =
      (C0 p).comp Ttt + (2 : ℂ) • (C1 p).comp Tt + (C2 p).comp T0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply hLimit p Ttt f _ (fun n => A p (Ttt f) n + (2 : ℂ) • B p (Tt f) n + D p (T0 f) n)
      (((hConv0 p (Ttt f)).add ((hConv1 p (Tt f)).const_smul (2 : ℂ))).add (hConv2 p (T0 f)))
    intro n
    simp only [G,A,B,D,map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun H : L →L[ℂ] L => H f) (hGout p m).2.2.1
  have hAngular (p : Fin 2) : Tww.comp (Gcut p) = (C0 p).comp Tww := by
    apply ContinuousLinearMap.ext
    intro f
    apply hLimit p Tww f (C0 p (Tww f)) (A p (Tww f)) (hConv0 p (Tww f))
    intro n
    simp only [G,A,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun H : L →L[ℂ] L => H f) (hGout p m).2.2.2.1
  have hDrift (p : Fin 2) (P : L →L[ℂ] L) (d : ℂ)
      (hP : ∀ m, P.comp (Gstrip p m) = (M0 p m).comp P - (2 : ℂ) • (M1 p m).comp Tt -
        (M2 p m + d • M1 p m).comp T0) :
      P.comp (Gcut p) = (C0 p).comp P - (2 : ℂ) • (C1 p).comp Tt -
        (C2 p + d • C1 p).comp T0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply hLimit p P f _ (fun n => A p (P f) n - (2 : ℂ) • B p (Tt f) n -
      (D p (T0 f) n + d • B p (T0 f) n))
      (((hConv0 p (P f)).sub ((hConv1 p (Tt f)).const_smul (2 : ℂ))).sub
        ((hConv2 p (T0 f)).add ((hConv1 p (T0 f)).const_smul d)))
    intro n
    simp only [G,A,B,D,map_sum,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun H : L →L[ℂ] L => H f) (hP m)
  have hBopCut (p : Fin 2) : Bop.comp (Gcut p) =
      (C0 p).comp Bop - (2 : ℂ) • (C1 p).comp Tt - (C2 p + ((2*κ : ℝ) : ℂ) • C1 p).comp T0 :=
    hDrift p Bop ((2*κ : ℝ) : ℂ) (fun m => (hGout p m).2.2.2.2.1)
  have hNeg (H K : L →L[ℂ] L) :
      H + (-((2*κ : ℝ) : ℂ)) • K = H - ((2*κ : ℝ) : ℂ) • K := by
    apply ContinuousLinearMap.ext
    intro f
    let a : ℂ := ((2*κ : ℝ) : ℂ)
    change H f + (-a) • K f = H f - a • K f
    rw [sub_eq_add_neg]
    exact congrArg (H f + ·) (neg_smul a (K f))
  have hBoCut (p : Fin 2) : Bo.comp (Gcut p) =
      (C0 p).comp Bo - (2 : ℂ) • (C1 p).comp Tt - (C2 p - ((2*κ : ℝ) : ℂ) • C1 p).comp T0 := by
    have h := hDrift p Bo (-((2*κ : ℝ) : ℂ)) (fun m => by
      rw [hNeg]
      exact (hGout p m).2.2.2.2.2)
    rw [hNeg] at h
    exact h
  run_tac liftM (recordBoundary "ALL_SAME_GLOBAL_GRAPH_SLOTS_AND_BOTH_DRIFT_SIGNS")

  have hZero (p : Fin 2) (j : Fin 3) (f : L) : ZeroBeforeCut (M p j f) := by
    filter_upwards [hM p j f] with t ht ht2
    rw [ht]
    have hz : order (cutPower p) j t = 0 := by
      have he := cutoff_jets_zero_left p ht2
      fin_cases j
      · exact he.1
      · exact he.2.1
      · exact he.2.2
    rw [hz,Complex.ofReal_zero,zero_smul]
  have hZeroG (p : Fin 2) (f : L) : ZeroBeforeCut (Gcut p f) :=
    zeroBeforeCut_sub (zeroBeforeCut_sub (hZero p 0 f)
      (zeroBeforeCut_smul 2 (hZero p 1 (Tt f)))) (hZero p 2 (T0 f))
  have hZeroT (p : Fin 2) (f : L) : ZeroBeforeCut (T0 (Gcut p f)) := by
    rw [show T0 (Gcut p f) = C0 p (T0 f) from congrArg (fun H : L →L[ℂ] L => H f) (hFirst p)]
    exact hZero p 0 (T0 f)
  have hZeroB (p : Fin 2) (P : L →L[ℂ] L) (d : ℂ) (f : L)
      (hP : P.comp (Gcut p) = (C0 p).comp P - (2 : ℂ) • (C1 p).comp Tt -
        (C2 p + d • C1 p).comp T0) : ZeroBeforeCut (P (Gcut p f)) := by
    have he := congrArg (fun H : L →L[ℂ] L => H f) hP
    simp only [ContinuousLinearMap.comp_apply,sub_apply,
      smul_apply,add_apply] at he
    rw [he]
    exact zeroBeforeCut_sub (zeroBeforeCut_sub (hZero p 0 (P f))
      (zeroBeforeCut_smul 2 (hZero p 1 (Tt f))))
      (zeroBeforeCut_add (hZero p 2 (T0 f)) (zeroBeforeCut_smul _ (hZero p 1 (T0 f))))
  have hZeroBo (p : Fin 2) (f : L) : ZeroBeforeCut (Bo (Gcut p f)) := by
    apply hZeroB p Bo (-((2*κ : ℝ) : ℂ)) f
    rw [hNeg]
    exact hBoCut p
  obtain ⟨S0,S1,_,_,hS0,hS1,_,hCompact⟩ :=
    OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets.the_same_modal_normal_domain_has_compact_localized_order_zero_and_one_time_jets
      V b freq e hFinite
  have he0 : S0 = T0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply F.injective
    exact Lp.ext ((hS0 f).trans (hT0 f).symm)
  have he1 : S1 = Tt := by
    apply ContinuousLinearMap.ext
    intro f
    apply F.injective
    exact Lp.ext ((hS1 f).trans (hTt f).symm)
  have hSameCompact (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (N : L →L[ℂ] L) (hN : IsScalarMultiplier g N) :
      IsCompactOperator (N.comp T0) ∧ IsCompactOperator (N.comp Tt) := by
    obtain ⟨Q,hQ,h0,h1⟩ := hCompact g hg hgc
    have h := show Q = N by
      apply ContinuousLinearMap.ext
      intro f
      exact Lp.ext ((hQ f).trans (hN f).symm)
    rw [h,he0] at h0
    rw [h,he1] at h1
    exact ⟨h0,h1⟩
  refine ⟨C0,C1,C2,Gcut,hRead0,hRead1,hRead2,fun _ => rfl,hStrong,
    fun p => ⟨hFirst p,hTime p,hTimeTime p,hAngular p,hBopCut p,hBoCut p⟩,?_,?_⟩
  · intro p f
    filter_upwards [hZeroG p f,hZeroT p f,hZeroB p Bop _ f (hBopCut p),hZeroBo p f]
      with t hg ht hb ho ht2
    exact ⟨hg ht2,ht ht2,hb ht2,ho ht2⟩
  · intro p
    have h1 := hSameCompact (deriv (cutPower p)) (smooth_deriv (cutoff_smooth p))
      (cutoff_derivs_compact p).1 (C1 p) (hRead1 p)
    have h2 := hSameCompact (deriv (deriv (cutPower p))) (smooth_deriv (smooth_deriv (cutoff_smooth p)))
      (cutoff_derivs_compact p).2 (C2 p) (hRead2 p)
    exact ⟨h1.2,h1.1,h2.1⟩

run_cmd recordBoundary "ACTUAL_GLOBAL_CUTOFF_STRONG_LIMIT_GRAPH_AND_COMPACTNESS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDExhaustedEndStripsGiveTheirExactGlobalCutoffGraph
