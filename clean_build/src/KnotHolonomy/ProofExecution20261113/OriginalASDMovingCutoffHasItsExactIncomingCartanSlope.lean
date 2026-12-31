import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMovingCutoffHasItsExactIncomingCartanSlope

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1360:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d3fb4779af91_B1360_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev cutoffDensity (a t : ℝ) : ℝ :=
  2 * (1 - Real.smoothTransition (t - a)) * deriv Real.smoothTransition (t - a)

private theorem transition_diff : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp)

private theorem moved_cutoff_square_derivative (a t : ℝ) :
    HasDerivAt (fun x => (1 - Real.smoothTransition (x - a))^2) (-cutoffDensity a t) t := by
  have hArgument : HasDerivAt (fun x : ℝ => x - a) 1 t :=
    (hasDerivAt_id t).sub_const a
  have hTranslated : HasDerivAt (fun x : ℝ => Real.smoothTransition (x - a))
      (deriv Real.smoothTransition (t - a)) t := by
    simpa only [Function.comp_def,mul_one] using
      ((transition_diff (t-a)).hasDerivAt.comp t hArgument)
  have hComplement : HasDerivAt (fun x => 1 - Real.smoothTransition (x - a))
      (-deriv Real.smoothTransition (t-a)) t :=
    hTranslated.const_sub (1 : ℝ)
  convert hComplement.fun_pow 2 using 1
  simp only [cutoffDensity]
  ring

private theorem cutoff_density_facts (a : ℝ) :
    Continuous (cutoffDensity a) ∧ (∀ t, 0 ≤ cutoffDensity a t) ∧
      tsupport (cutoffDensity a) ⊆ Icc a (a+1) ∧
      Integrable (cutoffDensity a) volume ∧
      (∫ t : ℝ, cutoffDensity a t ∂volume) = 1 ∧
      (∫ t : ℝ in Icc a (a+1), cutoffDensity a t ∂volume) = 1 := by
  have hStep : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hStepC : Continuous Real.smoothTransition := hStep.continuous
  have hStepD : Continuous (deriv Real.smoothTransition) :=
    hStep.continuous_deriv (by simp)
  have hArg : Continuous (fun t : ℝ => t-a) := continuous_id.sub continuous_const
  have hContinuous : Continuous (cutoffDensity a) :=
    (continuous_const.mul (continuous_const.sub (hStepC.comp hArg))).mul (hStepD.comp hArg)
  have hNonnegative (t : ℝ) : 0 ≤ cutoffDensity a t :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
      Real.smoothTransition.monotone.deriv_nonneg
  have hOutside (t : ℝ) (ht : t ∉ Icc a (a+1)) : cutoffDensity a t = 0 := by
    by_cases hlt : t < a
    · have hLeft : Real.smoothTransition =ᶠ[𝓝 (t-a)] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds (sub_neg.mpr hlt)] with u hu
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
      have hzero := hLeft.deriv_eq.trans (deriv_const (t-a) (0 : ℝ))
      simp only [cutoffDensity, hzero, mul_zero]
    · have hgt : a + 1 < t := lt_of_not_ge (fun hle => ht ⟨le_of_not_gt hlt, hle⟩)
      have hOne : Real.smoothTransition (t-a) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp only [cutoffDensity,hOne,sub_self,mul_zero,zero_mul]
  have hSupport : tsupport (cutoffDensity a) ⊆ Icc a (a+1) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hn
    exact ht (hOutside t hn)
  have hInt : Integrable (cutoffDensity a) volume :=
    hContinuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hSupport)
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => moved_cutoff_square_derivative a t)
      (hContinuous.neg.intervalIntegrable a (a+1))
  rw [intervalIntegral.integral_neg] at hFTC
  have hZero : Real.smoothTransition (a-a) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_self a).le
  have hOne : Real.smoothTransition (a+1-a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hMass : (∫ t : ℝ in Icc a (a+1), cutoffDensity a t ∂volume) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
    have he : -(∫ t in a..(a+1), cutoffDensity a t) = -1 := by
      calc
        _ = (1 - Real.smoothTransition (a+1-a))^2 -
            (1 - Real.smoothTransition (a-a))^2 := hFTC
        _ = -1 := by rw [hZero,hOne]; norm_num
    linarith
  have hRestriction :
      (∫ t : ℝ in Icc a (a+1), cutoffDensity a t ∂volume) =
        ∫ t : ℝ, cutoffDensity a t ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hOutside
  exact ⟨hContinuous,hNonnegative,hSupport,hInt,hRestriction.symm.trans hMass,hMass⟩

run_cmd recordBoundary "ORIGINAL_NEGATIVE_CUTOFF_DERIVATIVE_AND_POSITIVE_UNIT_MASS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_moving_cutoff_flux_has_total_mass_one_and_recovers_the_cartan_slope :
let step := Real.smoothTransition;
  let A := fun n : ℕ => 3 + (n : ℝ);
  let ρ := fun a t : ℝ => 2 * (1 - step (t - a)) * deriv step (t - a);
  let shell := fun n : ℕ => Set.Icc (A n) (A n + 1);
  let dt := (volume : Measure ℝ);
  (∀ a t : ℝ, HasDerivAt (fun x => (1 - step (x - a))^2) (-ρ a t) t) ∧
  (∀ a : ℝ, Continuous (ρ a) ∧ (∀ t, 0 ≤ ρ a t) ∧
    tsupport (ρ a) ⊆ Set.Icc a (a + 1) ∧ Integrable (ρ a) dt ∧
    (∫ t : ℝ, ρ a t ∂dt) = 1 ∧
    (∫ t : ℝ in Set.Icc a (a + 1), ρ a t ∂dt) = 1) ∧
  ∀ (slope error : ℝ → ℝ) (b : ℝ),
    ContinuousOn slope (Set.Ioi 1) → ContinuousOn error (Set.Ioi 1) →
    Filter.Tendsto slope Filter.atTop (𝓝 b) →
    Filter.Tendsto error Filter.atTop (𝓝 0) →
    let flux := fun n t => ρ (A n) t * (slope t - 2 * error t);
    (∀ n, Integrable (flux n) dt ∧
      (∫ t : ℝ, flux n t ∂dt) = ∫ t : ℝ in shell n, flux n t ∂dt) ∧
    Filter.Tendsto (fun n => ∫ t : ℝ, flux n t ∂dt) Filter.atTop (𝓝 b)
:= by
  intro step A ρ shell dt
  refine ⟨moved_cutoff_square_derivative,cutoff_density_facts,?_⟩
  intro slope error b hs he hsLim heLim flux
  have hShellTail (n : ℕ) : shell n ⊆ Ioi (1 : ℝ) := by
    intro t ht
    have hleft : (3 : ℝ) + (n : ℝ) ≤ t := ht.1
    show 1 < t
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hIntOn (n : ℕ) : IntegrableOn (flux n) (shell n) dt :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      ((cutoff_density_facts (A n)).1.continuousOn.mul
        ((hs.mono (hShellTail n)).sub (continuousOn_const.mul (he.mono (hShellTail n)))))
  have hOutside (n : ℕ) (t : ℝ) (ht : t ∉ shell n) : flux n t = 0 := by
    have hz : ρ (A n) t = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      ht ((cutoff_density_facts (A n)).2.2.1 h))
    change ρ (A n) t * (slope t - 2 * error t) = 0
    rw [hz,zero_mul]
  have hIntegrable (n : ℕ) : Integrable (flux n) dt := by
    have hi : Integrable ((shell n).indicator (flux n)) dt :=
      (integrable_indicator_iff measurableSet_Icc).2 (hIntOn n)
    have heq : (shell n).indicator (flux n) = flux n := by
      funext t
      by_cases ht : t ∈ shell n
      · exact indicator_of_mem ht _
      · rw [indicator_of_notMem ht,hOutside n t ht]
    rwa [heq] at hi
  have hRestrict (n : ℕ) :
      (∫ t : ℝ, flux n t ∂dt) = ∫ t : ℝ in shell n, flux n t ∂dt :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hOutside n)).symm
  refine ⟨fun n => ⟨hIntegrable n,hRestrict n⟩,?_⟩
  run_tac liftM (recordBoundary "ACTUAL_FLUX_INTEGRABLE_ON_ITS_TRANSLATED_SHELL")
  have hgLim : Tendsto (fun t => slope t - 2 * error t) atTop (𝓝 b) := by
    simpa only [mul_zero,sub_zero] using
      hsLim.sub (tendsto_const_nhds.mul heLim : Tendsto (fun t => 2 * error t) atTop (𝓝 (2 * (0 : ℝ))))
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨T,hT⟩ := (Metric.tendsto_atTop.1 hgLim) (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := exists_nat_ge T
  refine ⟨N,fun n hn => ?_⟩
  have hTn : T ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hEstimate (t : ℝ) (ht : t ∈ shell n) :
      b - ε/2 ≤ slope t - 2 * error t ∧ slope t - 2 * error t ≤ b + ε/2 := by
    have hleft : (3 : ℝ) + n ≤ t := ht.1
    have hTail : T ≤ t := by linarith
    have hErr := hT t hTail
    rw [Real.dist_eq,abs_lt] at hErr
    exact ⟨by linarith [hErr.1],by linarith [hErr.2]⟩
  have hρ : IntegrableOn (ρ (A n)) (shell n) dt := (cutoff_density_facts (A n)).2.2.2.1.integrableOn
  have hMass : (∫ t : ℝ in shell n, ρ (A n) t ∂dt) = 1 := (cutoff_density_facts (A n)).2.2.2.2.2
  have hLower := setIntegral_mono_on (hρ.mul_const (b-ε/2)) (hIntOn n) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (hEstimate t ht).1 ((cutoff_density_facts (A n)).2.1 t))
  have hUpper := setIntegral_mono_on (hIntOn n) (hρ.mul_const (b+ε/2)) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (hEstimate t ht).2 ((cutoff_density_facts (A n)).2.1 t))
  rw [integral_mul_const,hMass,one_mul] at hLower hUpper
  rw [hRestrict n,Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

run_cmd recordBoundary "EXACT_UNIT_MASS_AND_INCOMING_CARTAN_SLOPE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDMovingCutoffHasItsExactIncomingCartanSlope
