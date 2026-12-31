import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalWeightedForcedCartanModeHasItsExactAffineSlope

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1357:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1357_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_ee7297671083_B1357_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"




private abbrev halfLine : Set ℝ := Ioi (1 : ℝ)
private abbrev halfVolume : Measure ℝ := (volume : Measure ℝ).restrict halfLine
private abbrev halfTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ halfLine
private abbrev tailIntegral (g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in Ioi t, g s
private abbrev shiftExp (c t : ℝ) : ℝ := Real.exp (c * (t - 1))
private abbrev adjointTest (κ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℂ :=
  -((deriv (deriv ψ) t : ℝ) : ℂ) +
    (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ) - (κ : ℂ)^2 * (ψ t : ℂ)

private theorem exponential_integral (ε A t : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun s => A * shiftExp (-ε) s) (Ioi t) volume ∧
      (∫ s in Ioi t, A * shiftExp (-ε) s) = (A / ε) * shiftExp (-ε) t := by
  have hSplit (s : ℝ) : shiftExp (-ε) s = Real.exp ε * Real.exp (-ε * s) := by
    change Real.exp (-ε * (s - 1)) = Real.exp ε * Real.exp (-ε * s)
    rw [← Real.exp_add]
    congr 1
    ring
  have hExp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) t
  constructor
  · exact ((hExp.const_mul (Real.exp ε)).const_mul A).congr
      (Eventually.of_forall fun s => congrArg (A * ·) (hSplit s).symm)
  · simp_rw [hSplit, integral_const_mul]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hε) t, neg_div_neg_eq]
    ring

private theorem integrable_tail_of_bound (g : ℝ → ℂ) (ε A : ℝ)
    (hε : 0 < ε) (hg : ContinuousOn g halfLine)
    (hBound : ∀ s ∈ halfLine, ‖g s‖ ≤ A * shiftExp (-ε) s) :
    ∀ t ∈ halfLine, Integrable g ((volume : Measure ℝ).restrict (Ioi t)) ∧
      ‖tailIntegral g t‖ ≤ (A / ε) * shiftExp (-ε) t := by
  intro t ht
  obtain ⟨hExp, hValue⟩ := exponential_integral ε A t hε
  have hSub : Ioi t ⊆ halfLine := Ioi_subset_Ioi ht.le
  have hAE : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioi t)),
      ‖g s‖ ≤ A * shiftExp (-ε) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hBound s (hSub hs)
  have hInt : Integrable g ((volume : Measure ℝ).restrict (Ioi t)) :=
    hExp.mono' ((hg.mono hSub).aestronglyMeasurable measurableSet_Ioi) hAE
  refine ⟨hInt, ?_⟩
  calc
    ‖tailIntegral g t‖ ≤ ∫ s in Ioi t, ‖g s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi t, A * shiftExp (-ε) s := integral_mono_ae hInt.norm hExp hAE
    _ = _ := hValue

private theorem hasDerivAt_tail (g : ℝ → ℂ) (hg : ContinuousOn g halfLine)
    (hInt : ∀ t ∈ halfLine, IntegrableOn g (Ioi t) volume) (t : ℝ) (ht : t ∈ halfLine) :
    HasDerivAt (tailIntegral g) (-g t) t := by
  have hN : halfLine ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have hc : ContinuousAt g t := hg.continuousAt hN
  have hFund : HasDerivAt (fun x => ∫ s in t..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (by simp) (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht) hc
  apply (hFund.const_sub (tailIntegral g t)).congr_of_eventuallyEq
  filter_upwards [hN] with x hx
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hInt t ht) (hInt x hx)]
  exact (sub_sub_cancel _ _).symm

private theorem tendsto_zero_of_exp_bound (g : ℝ → ℂ) (ε A : ℝ) (hε : 0 < ε)
    (hg : ∀ t ∈ halfLine, ‖g t‖ ≤ A * shiftExp (-ε) t) :
    Tendsto g atTop (𝓝 0) := by
  have hSub : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun z => ⟨z + 1, ?_⟩
    intro t ht
    linarith
  have hExp : Tendsto (shiftExp (-ε)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hSub.const_mul_atTop_of_neg (neg_lt_zero.mpr hε))
  have hDom : ∀ᶠ t : ℝ in atTop, ‖g t‖ ≤ A * shiftExp (-ε) t :=
    (eventually_gt_atTop (1 : ℝ)).mono fun t ht => hg t ht
  exact squeeze_zero_norm' hDom (by simpa only [mul_zero] using hExp.const_mul A)

private theorem decaying_weight_memLp (κ ε A : ℝ) (hκ : 0 < κ) (hε : 0 < ε)
    {r : ℝ → ℂ} (hr : ContinuousOn r halfLine)
    (hBound : ∀ t ∈ halfLine, ‖r t‖ ≤ A * shiftExp (-ε) t) :
    MemLp (fun t => (shiftExp (-κ) t : ℂ) * r t) 2 halfVolume := by
  let v := fun t => (shiftExp (-κ) t : ℂ) * r t
  have hE (a : ℝ) : Continuous (shiftExp a) := by
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hv : ContinuousOn v halfLine :=
    (Complex.continuous_ofReal.comp (hE (-κ))).continuousOn.mul hr
  have hsq := (exponential_integral (2 * (κ + ε)) (A ^ 2) 1 (by positivity)).1
  apply (memLp_two_iff_integrable_sq_norm (hv.aestronglyMeasurable measurableSet_Ioi)).mpr
  apply hsq.mono' ((hv.norm.pow 2).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := halfLine) measurableSet_Ioi]
    with t ht
  have hb : ‖v t‖ ≤ A * shiftExp (-(κ + ε)) t := by
    rw [show ‖v t‖ = shiftExp (-κ) t * ‖r t‖ by
      change ‖(shiftExp (-κ) t : ℂ) * r t‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
    calc
      shiftExp (-κ) t * ‖r t‖ ≤ shiftExp (-κ) t * (A * shiftExp (-ε) t) :=
        mul_le_mul_of_nonneg_left (hBound t ht) (Real.exp_pos _).le
      _ = A * (shiftExp (-κ) t * shiftExp (-ε) t) := by ring
      _ = _ := by
        change A * (Real.exp (-κ * (t - 1)) * Real.exp (-ε * (t - 1))) =
          A * Real.exp (-(κ + ε) * (t - 1))
        rw [← Real.exp_add]
        congr 2
        ring
  have heq : (shiftExp (-(κ + ε)) t) ^ 2 = shiftExp (-(2 * (κ + ε))) t := by
    change (Real.exp (-(κ + ε) * (t - 1))) ^ 2 =
      Real.exp (-(2 * (κ + ε)) * (t - 1))
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change ‖‖v t‖ ^ 2‖ ≤ A ^ 2 * shiftExp (-(2 * (κ + ε))) t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v t‖), mul_pow, heq] using
    (pow_le_pow_left₀ (norm_nonneg _) hb 2)


private theorem derivative_of_test {φ : ℝ → ℝ} (h : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (deriv φ) := by
  have h' : ContDiff ℝ (1 + 1) φ := by convert h using 1; norm_num
  exact (contDiff_succ_iff_deriv.mp h').2.2

private theorem compact_test_interval {φ : ℝ → ℝ} (h : halfTest φ) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ tsupport φ ⊆ Ioo a b := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨l, hl, hmin⟩ := h.2.1.exists_isMinOn hn continuousOn_id
    obtain ⟨r, hr, hmax⟩ := h.2.1.exists_isMaxOn hn continuousOn_id
    have h1 : (1 : ℝ) < l := h.2.2 hl
    have hlr : l ≤ r := hmin hr
    refine ⟨(1 + l) / 2, r + 1, by linarith, by linarith, ?_⟩
    intro t ht
    have hlt : l ≤ t := hmin ht
    have htr : t ≤ r := hmax ht
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hn
    refine ⟨2, 3, by norm_num, by norm_num, ?_⟩
    rw [hn]
    exact empty_subset _

private theorem interval_eq_half_of_vanishing {g : ℝ → ℂ} {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (h : ∀ t ∉ Ioo a b, g t = 0) :
    (∫ t in a..b, g t) = ∫ t, g t ∂halfVolume := by
  rw [intervalIntegral.integral_of_le hab]
  have hSub : Ioc a b ⊆ halfLine := fun t ht => ha.trans ht.1
  rw [← Measure.restrict_restrict_of_subset hSub]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => h t (fun hm => ht ⟨hm.1, hm.2.le⟩))

private theorem twice_integrate_tail {f tail r : ℝ → ℂ}
    (hf : ContinuousOn f halfLine)
    (hTail : ∀ t ∈ halfLine, HasDerivAt tail (-f t) t)
    (hr : ∀ t ∈ halfLine, HasDerivAt r (tail t) t)
    {φ : ℝ → ℝ} (hφ : halfTest φ) :
    -(∫ t, r t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂halfVolume) =
      ∫ t, f t * (φ t : ℂ) ∂halfVolume := by
  obtain ⟨a, b, ha, hab, hSupp⟩ := compact_test_interval hφ
  have hIn : uIcc a b ⊆ halfLine := by
    rw [uIcc_of_le hab.le]
    exact fun t ht => lt_of_lt_of_le ha ht.1
  have hTailCont : ContinuousOn tail halfLine :=
    fun t ht => (hTail t ht).continuousAt.continuousWithinAt
  have hφ' := derivative_of_test hφ.1
  have hφ'Cont := hφ'.continuous
  have hφ''Cont := hφ'.continuous_deriv le_rfl
  have hφDeriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => (φ s : ℂ)) ((deriv φ t : ℝ) : ℂ) t := fun t _ =>
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hφ.1.differentiable (by norm_num) t).hasDerivAt)
  have hφ'Deriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => ((deriv φ s : ℝ) : ℂ)) ((deriv (deriv φ) t : ℝ) : ℂ) t :=
    fun t _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hφ'.differentiable one_ne_zero t).hasDerivAt)
  have hZero (t : ℝ) (ht : t ∉ Ioo a b) :
      φ t = 0 ∧ deriv φ t = 0 ∧ deriv (deriv φ) t = 0 := by
    have hO : t ∉ tsupport φ := fun hm => ht (hSupp hm)
    have hO' : t ∉ tsupport (deriv φ) := fun hm => hO (tsupport_deriv_subset hm)
    have hO'' : t ∉ tsupport (deriv (deriv φ)) := fun hm => hO' (tsupport_deriv_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hO, image_eq_zero_of_notMem_tsupport hO',
      image_eq_zero_of_notMem_tsupport hO''⟩
  have ha0 := hZero a (fun h => (lt_irrefl a) h.1)
  have hb0 := hZero b (fun h => (lt_irrefl b) h.2)
  have hFirst := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hr t (hIn ht)) hφ'Deriv ((hTailCont.mono hIn).intervalIntegrable)
    ((Complex.continuous_ofReal.comp hφ''Cont).intervalIntegrable a b)
  have hSecond := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hTail t (hIn ht)) hφDeriv ((hf.neg.mono hIn).intervalIntegrable)
    ((Complex.continuous_ofReal.comp hφ'Cont).intervalIntegrable a b)
  simp only [ha0.2.1, hb0.2.1, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub] at hFirst
  simp only [ha0.1, hb0.1, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub,
    neg_mul, intervalIntegral.integral_neg, neg_neg] at hSecond
  have hLeft := interval_eq_half_of_vanishing
    (g := fun t => r t * ((deriv (deriv φ) t : ℝ) : ℂ)) ha hab.le
    (fun t ht => by rw [(hZero t ht).2.2, Complex.ofReal_zero, mul_zero])
  have hRight := interval_eq_half_of_vanishing (g := fun t => f t * (φ t : ℂ))
    ha hab.le (fun t ht => by rw [(hZero t ht).1, Complex.ofReal_zero, mul_zero])
  rw [← hLeft, ← hRight, hFirst, neg_neg]
  exact hSecond

private theorem real_exp_derivative (c t : ℝ) :
    HasDerivAt (shiftExp c) (c * shiftExp c t) t := by
  have h : HasDerivAt (fun s : ℝ => c * (s - 1)) c t := by
    simpa using ((hasDerivAt_id t).sub_const 1).const_mul c
  simpa [mul_comm] using h.exp

private theorem weighted_tail_weak (κ : ℝ) {f tail r : ℝ → ℂ}
    (hf : ContinuousOn f halfLine)
    (hTail : ∀ t ∈ halfLine, HasDerivAt tail (-f t) t)
    (hr : ∀ t ∈ halfLine, HasDerivAt r (tail t) t)
    (ψ : ℝ → ℝ) (hψ : halfTest ψ) :
    (∫ t, ((shiftExp (-κ) t : ℂ) * r t) * adjointTest κ ψ t ∂halfVolume) =
      ∫ t, (shiftExp (-κ) t : ℂ) * f t * (ψ t : ℂ) ∂halfVolume := by
  let E := shiftExp (-κ)
  let φ : ℝ → ℝ := fun t => E t * ψ t
  have hE : ContDiff ℝ ∞ E :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hφ : halfTest φ :=
    ⟨(hE.of_le (by simp)).mul hψ.1, hψ.2.1.mul_left,
      (tsupport_mul_subset_right (f := E) (g := ψ)).trans hψ.2.2⟩
  have hψ' := derivative_of_test hψ.1
  have hψdiff (t : ℝ) : HasDerivAt ψ (deriv ψ t) t :=
    (hψ.1.differentiable (by norm_num) t).hasDerivAt
  have hφ' (t : ℝ) : HasDerivAt φ (E t * (deriv ψ t - κ * ψ t)) t := by
    convert (real_exp_derivative (-κ) t).mul (hψdiff t) using 1
    ring
  have hφ'_eq : deriv φ = fun t => E t * (deriv ψ t - κ * ψ t) :=
    funext fun t => (hφ' t).deriv
  have hφ'' (t : ℝ) :
      HasDerivAt (deriv φ)
        (E t * (deriv (deriv ψ) t - 2 * κ * deriv ψ t + κ^2 * ψ t)) t := by
    rw [hφ'_eq]
    have hD := (hψ'.differentiable one_ne_zero t).hasDerivAt
    convert (real_exp_derivative (-κ) t).mul (hD.sub ((hψdiff t).const_mul κ)) using 1
    simp only [E, Pi.sub_apply]
    ring
  calc
    (∫ t, ((E t : ℂ) * r t) * adjointTest κ ψ t ∂halfVolume) =
        -(∫ t, r t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂halfVolume) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change (E t : ℂ) * r t * adjointTest κ ψ t =
        -(r t * ((deriv (deriv φ) t : ℝ) : ℂ))
      rw [(hφ'' t).deriv]
      simp only [adjointTest, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    _ = ∫ t, f t * (φ t : ℂ) ∂halfVolume := twice_integrate_tail hf hTail hr hφ
    _ = ∫ t, (E t : ℂ) * f t * (ψ t : ℂ) ∂halfVolume := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [φ, Complex.ofReal_mul]
      ring

private theorem adjoint_test_memLp {ψ : ℝ → ℝ} (hψ : halfTest ψ) (κ : ℝ) :
    MemLp (adjointTest κ ψ) 2 halfVolume := by
  have hψ' := derivative_of_test hψ.1
  have hc : Continuous (adjointTest κ ψ) :=
    ((Complex.continuous_ofReal.comp (hψ'.continuous_deriv le_rfl)).neg.add
      ((Complex.continuous_ofReal.comp hψ'.continuous).const_mul _)).sub
      ((Complex.continuous_ofReal.comp hψ.1.continuous).const_mul _)
  apply hc.memLp_of_hasCompactSupport
  refine hψ.2.1.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
  intro t ht
  by_contra h
  have h1 : t ∉ tsupport (deriv ψ) := fun hm => h (tsupport_deriv_subset hm)
  have h2 : t ∉ tsupport (deriv (deriv ψ)) := fun hm => h1 (tsupport_deriv_subset hm)
  apply ht
  simp only [adjointTest, image_eq_zero_of_notMem_tsupport h,
    image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
    Complex.ofReal_zero, neg_zero, mul_zero, add_zero, sub_zero]

private theorem opposite_weights_cancel (κ t : ℝ) :
    (shiftExp κ t : ℂ) * (shiftExp (-κ) t : ℂ) = 1 := by
  change (Real.exp (κ * (t - 1)) : ℂ) * (Real.exp (-κ * (t - 1)) : ℂ) = 1
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  have h : κ * (t - 1) + -κ * (t - 1) = 0 := by ring
  rw [h, Real.exp_zero, Complex.ofReal_one]

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_actual_forced_incoming_zero_mode_has_one_affine_part_and_decaying_first_jet :
  let I := Set.Ioi (1 : ℝ);
  let dt := (volume : Measure ℝ);
  let μ := dt.restrict I;
  let Test := fun ψ : ℝ → ℝ => ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
  ∀ (κ ε C : ℝ), 0 < κ → 0 < ε → 0 ≤ C →
    ∀ (f : ℝ → ℂ) (u : Lp ℂ 2 μ), ContinuousOn f I →
    (∀ t ∈ I, ‖f t‖ ≤ C * Real.exp (-ε * (t - 1))) →
    (∀ ψ : ℝ → ℝ, Test ψ →
      (∫ t : ℝ, u t * (-((deriv (deriv ψ) t : ℝ) : ℂ) +
          (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ) - (κ : ℂ)^2 * (ψ t : ℂ)) ∂μ) =
        ∫ t : ℝ, (Real.exp (-κ * (t - 1)) : ℂ) * f t * (ψ t : ℂ) ∂μ) →
    let tail := fun t : ℝ => ∫ s : ℝ in Set.Ioi t, f s;
    let r := fun t : ℝ => -(∫ s : ℝ in Set.Ioi t, tail s);
    let vpart := fun t : ℝ => (Real.exp (-κ * (t - 1)) : ℂ) * r t;
    (∀ t ∈ I, Integrable f (dt.restrict (Set.Ioi t)) ∧
      Integrable tail (dt.restrict (Set.Ioi t)) ∧
      HasDerivAt r (tail t) t ∧ HasDerivAt tail (-f t) t ∧
      ‖r t‖ ≤ (C / ε^2) * Real.exp (-ε * (t - 1)) ∧
      ‖tail t‖ ≤ (C / ε) * Real.exp (-ε * (t - 1))) ∧
    MemLp vpart 2 μ ∧
    (∀ ψ : ℝ → ℝ, Test ψ →
      (∫ t : ℝ, vpart t * (-((deriv (deriv ψ) t : ℝ) : ℂ) +
          (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ) - (κ : ℂ)^2 * (ψ t : ℂ)) ∂μ) =
        ∫ t : ℝ, (Real.exp (-κ * (t - 1)) : ℂ) * f t * (ψ t : ℂ) ∂μ) ∧
    ∃ a b : ℂ,
      let v := fun t : ℝ => a + b * ((t - 1 : ℝ) : ℂ) + r t;
      (fun t : ℝ => (Real.exp (κ * (t - 1)) : ℂ) * u t) =ᵐ[μ] v ∧
      (∀ a' b' : ℂ, (fun t : ℝ => (Real.exp (κ * (t - 1)) : ℂ) * u t)
        =ᵐ[μ] (fun t => a' + b' * ((t - 1 : ℝ) : ℂ) + r t) → a' = a ∧ b' = b) ∧
      (∀ t ∈ I, HasDerivAt v (b + tail t) t) ∧
      Tendsto (fun t : ℝ => v t - (a + b * ((t - 1 : ℝ) : ℂ))) atTop (𝓝 0) ∧
      Tendsto (deriv v) atTop (𝓝 b) := by
  classical
  intro I dt μ Test κ ε C hκ hε _hC f u hf hForce hWeak tail r vpart
  have hfBound : ∀ t ∈ halfLine, Integrable f (dt.restrict (Ioi t)) ∧
      ‖tail t‖ ≤ (C / ε) * shiftExp (-ε) t :=
    integrable_tail_of_bound f ε C hε hf hForce
  have hTailDeriv (t : ℝ) (ht : t ∈ halfLine) : HasDerivAt tail (-f t) t :=
    hasDerivAt_tail f hf (fun s hs => (hfBound s hs).1) t ht
  have hTailCont : ContinuousOn tail halfLine :=
    fun t ht => (hTailDeriv t ht).continuousAt.continuousWithinAt
  have hTailBound : ∀ t ∈ halfLine, Integrable tail (dt.restrict (Ioi t)) ∧
      ‖tailIntegral tail t‖ ≤ ((C / ε) / ε) * shiftExp (-ε) t :=
    integrable_tail_of_bound tail ε (C / ε) hε hTailCont (fun t ht => (hfBound t ht).2)
  have hRDeriv (t : ℝ) (ht : t ∈ halfLine) : HasDerivAt r (tail t) t := by
    have h := (hasDerivAt_tail tail hTailCont (fun s hs => (hTailBound s hs).1) t ht).neg
    have hr : -tailIntegral tail = r := by funext s; rfl
    rw [hr, neg_neg] at h
    exact h
  have hRBound (t : ℝ) (ht : t ∈ halfLine) :
      ‖r t‖ ≤ (C / ε^2) * shiftExp (-ε) t := by
    have hCoeff : (C / ε) / ε = C / ε ^ 2 := by
      field_simp [hε.ne'] <;> ring
    simpa only [r, norm_neg, hCoeff] using (hTailBound t ht).2
  have hRCont : ContinuousOn r halfLine :=
    fun t ht => (hRDeriv t ht).continuousAt.continuousWithinAt
  have hL : MemLp vpart 2 μ := decaying_weight_memLp κ ε (C / ε^2) hκ hε hRCont hRBound
  refine ⟨fun t ht => ⟨(hfBound t ht).1, (hTailBound t ht).1, hRDeriv t ht,
    hTailDeriv t ht, hRBound t ht, (hfBound t ht).2⟩, hL, ?_, ?_⟩
  · exact weighted_tail_weak κ hf hTailDeriv hRDeriv
  run_tac liftM (recordBoundary "SIGNED_TAIL_BOUNDS")
  have hPartWeak := weighted_tail_weak κ hf hTailDeriv hRDeriv
  let w : Lp ℂ 2 μ := u - hL.toLp vpart
  have hw : (fun t => w t) =ᵐ[μ] fun t => u t - vpart t := by
    filter_upwards [Lp.coeFn_sub u (hL.toLp vpart), hL.coeFn_toLp] with t hs hv
    change w t = u t - (hL.toLp vpart) t at hs
    rw [hs, hv]
  have hHom (ψ : ℝ → ℝ) (hψ : halfTest ψ) :
      (∫ t, w t * adjointTest κ ψ t ∂μ) = 0 := by
    have hTest := adjoint_test_memLp hψ κ
    have huInt : Integrable (fun t => u t * adjointTest κ ψ t) μ :=
      (Lp.memLp u).integrable_mul hTest
    have hvInt : Integrable (fun t => vpart t * adjointTest κ ψ t) μ :=
      hL.integrable_mul hTest
    calc
      (∫ t, w t * adjointTest κ ψ t ∂μ) =
          ∫ t, (u t * adjointTest κ ψ t - vpart t * adjointTest κ ψ t) ∂μ := by
        refine integral_congr_ae (hw.mono fun t ht => ?_)
        change w t = u t - vpart t at ht
        change w t * adjointTest κ ψ t =
          u t * adjointTest κ ψ t - vpart t * adjointTest κ ψ t
        rw [ht, sub_mul]
      _ = 0 := by
        rw [integral_sub huInt hvInt]
        exact sub_eq_zero.mpr ((hWeak ψ hψ).trans (hPartWeak ψ hψ).symm)
  run_tac liftM (recordBoundary "WEIGHTED_WEAK_FORCING")
  obtain ⟨k, hk, hUnique, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails.weak_weighted_scalar_half_line_modes_have_the_exact_L2_branches
      0 κ le_rfl w (by
        intro ψ hψ
        refine Eq.trans ?_ (hHom ψ hψ)
        apply integral_congr_ae
        filter_upwards with t
        simp only [adjointTest, Complex.ofReal_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        ring)
  let v : ℝ → ℂ := fun t => k.1 + k.2 * ((t - 1 : ℝ) : ℂ) + r t
  have hVDeriv (t : ℝ) (ht : t ∈ halfLine) : HasDerivAt v (k.2 + tail t) t := by
    have hLine : HasDerivAt (fun s => ((s - 1 : ℝ) : ℂ)) 1 t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const 1)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, id_eq] using h
    have h := ((hLine.const_mul k.2).const_add k.1).add (hRDeriv t ht)
    have hv : (fun s : ℝ => k.1 + k.2 * ((s - 1 : ℝ) : ℂ)) + r = v := by
      funext s
      rfl
    rw [hv, mul_one] at h
    exact h
  refine ⟨k.1, k.2, ?_, ?_, hVDeriv, ?_, ?_⟩
  · filter_upwards [hw, hk] with t htW htK
    have hProfile : w t = (shiftExp (-κ) t : ℂ) * (k.1 + k.2 * ((t - 1 : ℝ) : ℂ)) := by
      simpa using htK
    have hu : u t = w t + vpart t := by rw [htW, sub_add_cancel]
    change (shiftExp κ t : ℂ) * u t = _
    have hScale (c : ℂ) : (shiftExp κ t : ℂ) * ((shiftExp (-κ) t : ℂ) * c) = c := by
      rw [← mul_assoc, opposite_weights_cancel, one_mul]
    rw [hu, hProfile, show vpart t = (shiftExp (-κ) t : ℂ) * r t from rfl, mul_add]
    simp only [hScale]
  · intro a' b' h'
    have hk' := hUnique (a', b') (by
      filter_upwards [hw, h'] with t htW ht'
      change w t = if (0 : ℝ) = 0 then
        (shiftExp (-κ) t : ℂ) * (a' + b' * ((t - 1 : ℝ) : ℂ)) else _
      simp only [eq_self, ↓reduceIte]
      calc
        w t = u t - vpart t := htW
        _ = (shiftExp (-κ) t : ℂ) * ((shiftExp κ t : ℂ) * u t) - vpart t := by
          rw [← mul_assoc, mul_comm (shiftExp (-κ) t : ℂ), opposite_weights_cancel, one_mul]
        _ = _ := by
          change (shiftExp κ t : ℂ) * u t =
            a' + b' * ((t - 1 : ℝ) : ℂ) + r t at ht'
          rw [ht', show vpart t = (shiftExp (-κ) t : ℂ) * r t from rfl]
          ring)
    exact ⟨congrArg Prod.fst hk', congrArg Prod.snd hk'⟩
  · convert tendsto_zero_of_exp_bound r ε (C / ε^2) hε hRBound using 1
    funext t
    dsimp only
    ring
  · have hTailLim := tendsto_zero_of_exp_bound tail ε (C / ε) hε (fun t ht => (hfBound t ht).2)
    have hSumLim : Tendsto (fun t => k.2 + tail t) atTop (𝓝 k.2) := by
      simpa only [add_zero] using hTailLim.const_add k.2
    apply hSumLim.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact (hVDeriv t ht).deriv.symm

run_cmd recordBoundary "AFFINE_SLOPE_AND_LIMITS"

end KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalWeightedForcedCartanModeHasItsExactAffineSlope
