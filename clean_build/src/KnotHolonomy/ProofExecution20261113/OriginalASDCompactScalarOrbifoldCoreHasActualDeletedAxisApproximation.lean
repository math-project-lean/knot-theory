import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1043:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fec5d6f107cd_B1043_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := Model 4
private abbrev T2 := Model 2

private def cutoffEpsilon (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private def cutoffEta (n : ℕ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else
    Real.smoothTransition ((Real.log ‖z‖ - 2 * Real.log (cutoffEpsilon n)) /
      Real.log ((cutoffEpsilon n)⁻¹))

private theorem cutoffEpsilon_pos (n : ℕ) : 0 < cutoffEpsilon n :=
  pow_pos (by norm_num) _

private theorem cutoffEpsilon_lt_one (n : ℕ) : cutoffEpsilon n < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)

private theorem cutoffEpsilon_tends_zero : Tendsto cutoffEpsilon atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact h.comp (tendsto_add_atTop_nat 1)

private theorem original_log_profile :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ContDiff ℝ ∞ (cutoffEta n) ∧
      (∀ z, 0 ≤ cutoffEta n z ∧ cutoffEta n z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ (cutoffEpsilon n)^2 → cutoffEta n z = 0) ∧
      (∀ z, cutoffEpsilon n ≤ ‖z‖ → cutoffEta n z = 1) ∧
      Integrable (fun z => ‖fderiv ℝ (cutoffEta n) z‖^2) volume ∧
      (∫ z, ‖fderiv ℝ (cutoffEta n) z‖^2) ≤
        (2 * Real.pi * C ^ 2) / Real.log ((cutoffEpsilon n)⁻¹) := by
  obtain ⟨C,hC,h⟩ := OriginalCodimensionTwoSobolevExtension.normal_log_cutoff_has_vanishing_capacity_bound
  refine ⟨C,hC,?_⟩
  intro n
  obtain ⟨hsm,hb,hz,ho,_,_,hi,he⟩ := h (cutoffEpsilon n)
    (cutoffEpsilon_pos n) (cutoffEpsilon_lt_one n)
  exact ⟨hsm,hb,hz,ho,hi,he⟩

private theorem cutoff_energy_tends_zero :
    Tendsto (fun n => ∫⁻ z : ℂ, ENNReal.ofReal (‖fderiv ℝ (cutoffEta n) z‖^2))
      atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := original_log_profile
  let L (n : ℕ) := Real.log ((cutoffEpsilon n)⁻¹)
  have hL (n : ℕ) : L n = ((n : ℝ) + 1) * Real.log 2 := by
    dsimp only [L,cutoffEpsilon]
    rw [← inv_pow, one_div, inv_inv, Real.log_pow]
    push_cast
    rfl
  have hLtop : Tendsto L atTop atTop := by
    rw [show L = fun n : ℕ => ((n : ℝ) + 1) * Real.log 2 from funext hL]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hR : Tendsto (fun n => (2 * Real.pi * C ^ 2) / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hLtop
  have hE : Tendsto (fun n => ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ => zero_le)
  intro n
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal (h n).2.2.2.2.1
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h n).2.2.2.2.2

private def actualComplexNormal : E4 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ T2 ℂ).comp
    (originalActualComplexNormalSplit.toContinuousLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ T2 ℂ)).toContinuousLinearMap

private theorem actualComplexNormal_value (z : E4) :
    actualComplexNormal z = Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z) :=
  original_actual_complex_normal_split_normal_value z

private theorem actualComplexNormal_norm_le : ‖actualComplexNormal‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, ← originalActualComplexNormalSplit.norm_map x]
    exact WithLp.norm_snd_le (x := (originalActualComplexNormalSplit x : WithLp 2 (T2 × ℂ)))

private theorem actualComplexNormal_ne_zero {z : E4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    actualComplexNormal z ≠ 0 := by
  rw [actualComplexNormal_value]
  intro h
  apply hz
  exact Complex.orthonormalBasisOneI.repr.symm.injective (h.trans (map_zero _).symm)

private theorem cutoffEta_eventually_one (w : ℂ) (hw : w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, cutoffEta n w = 1 := by
  obtain ⟨_,_,h⟩ := original_log_profile
  filter_upwards [cutoffEpsilon_tends_zero.eventually_lt_const (norm_pos_iff.mpr hw)] with n hn
  exact (h n).2.2.2.1 w hn.le

private theorem normal_energy_on_compact_le (Q : Set E4) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ F : ℂ → ℝ≥0∞, Measurable F →
      (∫⁻ z in Q, F (actualComplexNormal z)) ≤ M * ∫⁻ w : ℂ, F w := by
  let e : E4 → T2 × ℂ := fun z => WithLp.ofLp (originalActualComplexNormalSplit z)
  have hm : MeasurePreserving e (volume : Measure E4) ((volume : Measure T2).prod volume) :=
    (WithLp.volume_preserving_ofLp T2 ℂ).comp originalActualComplexNormalSplit.measurePreserving
  have hc : Continuous e :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ T2 ℂ).continuous.comp originalActualComplexNormalSplit.continuous
  obtain ⟨R,hR⟩ := (hQ.image (continuous_fst.comp hc)).isBounded.subset_closedBall (0 : T2)
  let D := Metric.closedBall (0 : T2) R
  let I : T2 → ℝ≥0∞ := D.indicator 1
  have hI : Measurable I := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  refine ⟨volume D,(isCompact_closedBall _ _).measure_lt_top.ne, ?_⟩
  intro F hF
  calc
    _ ≤ ∫⁻ z : E4, I (e z).1 * F (e z).2 := by
      rw [← lintegral_indicator hQ.measurableSet]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ Q
      · have he : (e z).1 ∈ D := hR ⟨z,hz,rfl⟩
        simp only [Set.indicator_of_mem hz,I,Set.indicator_of_mem he,Pi.one_apply,one_mul]
        exact le_rfl
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    _ = ∫⁻ z : T2 × ℂ, I z.1 * F z.2 ∂((volume : Measure T2).prod volume) :=
      hm.lintegral_comp ((hI.comp measurable_fst).mul (hF.comp measurable_snd))
    _ = _ := by
      rw [lintegral_prod_mul hI.aemeasurable hF.aemeasurable]
      rw [show (∫⁻ x : T2, I x) = volume D by
        exact lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]

private theorem cutoff_patch_model_energy
    (Q : Set E4) (hQ : IsCompact Q) (b : E4 → ℝ) (hb : ContDiff ℝ ∞ b)
    (hb01 : ∀ z, 0 ≤ b z ∧ b z ≤ 1) :
    let f := fun n z => b z * (1 - cutoffEta n (actualComplexNormal z));
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n, ∫⁻ z in Q, ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2) ≠ ⊤) ∧
      Tendsto (fun n => ∫⁻ z in Q, ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2))
        atTop (𝓝 0) := by
  intro f
  obtain ⟨_,_,hη⟩ := original_log_profile
  have hy (n : ℕ) : ContDiff ℝ ∞ (fun z => cutoffEta n (actualComplexNormal z)) :=
    (hη n).1.comp actualComplexNormal.contDiff
  have hsm (n : ℕ) : ContDiff ℝ ∞ (f n) := hb.mul (contDiff_const.sub (hy n))
  have hC (n : ℕ) : Continuous (fun z => ‖fderiv ℝ (f n) z‖^2) :=
    ((hsm n).continuous_fderiv (by simp)).norm.pow 2
  refine ⟨hsm,?_,?_⟩
  · intro n
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      ((hasFiniteIntegral_iff_norm _).mp
        ((hC n).continuousOn.integrableOn_compact (μ := volume) hQ).hasFiniteIntegral).ne
  obtain ⟨A,hA⟩ := hQ.exists_bound_of_continuousOn (hb.continuous_fderiv (by simp)).continuousOn
  let K := max A 0
  let R := fun n z => ENNReal.ofReal (2*K^2*(1-cutoffEta n (actualComplexNormal z))^2)
  let S := fun n z => ENNReal.ofReal (2*‖fderiv ℝ (cutoffEta n) (actualComplexNormal z)‖^2)
  have hR (n : ℕ) : Measurable (R n) :=
    ENNReal.measurable_ofReal.comp (((continuous_const.sub (hy n).continuous).pow 2).const_mul _).measurable
  have hS (n : ℕ) : Measurable (S n) :=
    ENNReal.measurable_ofReal.comp
      ((((hη n).1.continuous_fderiv (by simp)).norm.comp actualComplexNormal.continuous).pow 2
        |>.const_mul 2).measurable
  have hbound (n : ℕ) (z : E4) (hz : z ∈ Q) :
      ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2) ≤ R n z + S n z := by
    have hd : ‖fderiv ℝ (fun x => cutoffEta n (actualComplexNormal x)) z‖ ≤
        ‖fderiv ℝ (cutoffEta n) (actualComplexNormal z)‖ := by
      change ‖fderiv ℝ (cutoffEta n ∘ actualComplexNormal) z‖ ≤ _
      rw [(((hη n).1.differentiable (by simp) _).hasFDerivAt.comp z
        actualComplexNormal.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left actualComplexNormal_norm_le (norm_nonneg _)).trans_eq (mul_one _))
    have hbD : ‖fderiv ℝ b z‖ ≤ K := (hA z hz).trans (le_max_left _ _)
    have hcD : ‖fderiv ℝ (f n) z‖ ≤
        K * (1-cutoffEta n (actualComplexNormal z)) +
          ‖fderiv ℝ (cutoffEta n) (actualComplexNormal z)‖ := by
      dsimp only [f]
      rw [fderiv_fun_mul (hb.differentiable (by simp) _) ((contDiff_const.sub (hy n)).differentiable (by simp) _),
        fderiv_const_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (hb01 z).1,abs_of_nonneg (sub_nonneg.mpr ((hη n).2.1 _).2)]
      have h₁ := mul_le_mul (hb01 z).2 hd (norm_nonneg _) zero_le_one
      have h₂ := mul_le_mul_of_nonneg_left hbD (sub_nonneg.mpr ((hη n).2.1 (actualComplexNormal z)).2)
      linarith only [h₁,h₂]
    dsimp only [R,S]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hs := pow_le_pow_left₀ (norm_nonneg _) hcD 2
    nlinarith only [hs, sq_nonneg (K * (1-cutoffEta n (actualComplexNormal z)) -
      ‖fderiv ℝ (cutoffEta n) (actualComplexNormal z)‖)]
  have hRL : Tendsto (fun n => ∫⁻ z in Q, R n z) atTop (𝓝 0) := by
    have hlim := tendsto_lintegral_of_dominated_convergence
      (μ := (volume : Measure E4).restrict Q) (f := 0)
      (fun _ => ENNReal.ofReal (2*K^2)) hR
    suffices H : Tendsto (fun n => ∫⁻ z in Q, R n z) atTop (𝓝 (∫⁻ _z in Q, (0 : ℝ≥0∞))) by
      simpa only [lintegral_zero] using H
    apply hlim
    · intro n
      exact Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (by
        have hp := (hη n).2.1 (actualComplexNormal z)
        have hs := pow_le_pow_left₀ (sub_nonneg.mpr hp.2)
          (show 1-cutoffEta n (actualComplexNormal z) ≤ 1 by linarith [hp.1]) 2
        have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*K^2 by positivity)
        simpa only [one_pow,mul_one] using ht)
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.measure_lt_top.ne
    · filter_upwards [original_normal_axis_ae_nonzero.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoffEta_eventually_one _ (actualComplexNormal_ne_zero hz)] with n hn
      simp [R,hn]
  obtain ⟨M,hM,hMle⟩ := normal_energy_on_compact_le Q hQ
  have hSL : Tendsto (fun n => ∫⁻ z in Q, S n z) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => M * (2 * ∫⁻ w : ℂ,
        ENNReal.ofReal (‖fderiv ℝ (cutoffEta n) w‖^2))) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul cutoff_energy_tends_zero
        (Or.inr (show (2 : ℝ≥0∞) ≠ ⊤ by simp))
      rw [mul_zero] at h
      have hMlim := ENNReal.Tendsto.const_mul h (Or.inr hM)
      rwa [mul_zero] at hMlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro n
    have hmF : Measurable (fun w : ℂ => ENNReal.ofReal (2 * ‖fderiv ℝ (cutoffEta n) w‖^2)) :=
      (ENNReal.measurable_ofReal.comp
        ((((hη n).1.continuous_fderiv (by simp)).norm.pow 2).const_mul 2).measurable)
    refine (hMle _ hmF).trans_eq ?_
    congr 1
    simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat,
      lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
  have hsum := hRL.add hSL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hsum) (fun _ => zero_le)
  intro n
  exact (setLIntegral_mono' hQ.measurableSet (hbound n)).trans_eq
    (lintegral_add_left (hR n) _)

run_cmd recordBoundary "EXACT_LOG_PROFILE_AND_MODEL_CAPACITY_DECL_DONE"

private def radialPlateau (a : E4) (r : ℝ) (z : E4) : ℝ :=
  Real.smoothTransition ((r^2 - ‖z-a‖^2) / (r^2 - (r/2)^2))

private theorem radialPlateau_smooth (a : E4) (r : ℝ) :
    ContDiff ℝ ∞ (radialPlateau a r) := by
  unfold radialPlateau
  have hnorm : ContDiff ℝ ∞ (fun z : E4 => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have h : ContDiff ℝ ∞ (fun z : E4 => ‖z-a‖^2) :=
    hnorm.comp (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h).div_const _)

private theorem radialPlateau_bounds (a : E4) (r : ℝ) (z : E4) :
    0 ≤ radialPlateau a r z ∧ radialPlateau a r z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem radialPlateau_zero {a z : E4} {r : ℝ} (hr : 0 < r)
    (hz : z ∉ Metric.closedBall a r) : radialPlateau a r z = 0 := by
  unfold radialPlateau
  have h : r ≤ ‖z-a‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm,not_le] using (not_le.mp (fun hh : ‖z-a‖ ≤ r => hz (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hh))).le
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h 2))
      (by nlinarith [sq_pos_of_pos hr]))

private theorem radialPlateau_one {a z : E4} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ Metric.closedBall a (r/2)) : radialPlateau a r z = 1 := by
  unfold radialPlateau
  have h : ‖z-a‖ ≤ r/2 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by nlinarith [sq_pos_of_pos hr] : 0 < r^2 - (r/2)^2)).mpr
  have hsq := pow_le_pow_left₀ (norm_nonneg (z-a)) h 2
  linarith

private theorem radialPlateau_cover (ν : ℕ) {a : E4}
    (ha : ASDGeometry.normalProjection a = 0) (r : ℝ) (z : E4) :
    radialPlateau a r (ASDGeometry.normalUniformizingCoordinates ν z) = radialPlateau a r z := by
  unfold radialPlateau
  have hd := original_normal_uniformizing_dist_from_axis ν a z ha
  rw [dist_eq_norm,dist_eq_norm] at hd
  rw [hd]

private theorem cutoffEta_cover (ν n : ℕ) (z : E4) :
    cutoffEta n (actualComplexNormal (ASDGeometry.normalUniformizingCoordinates ν z)) =
    cutoffEta n (actualComplexNormal z) := by
  have h := (original_normal_uniformizing_base_and_normal ν z).2
  have hn : ‖actualComplexNormal (ASDGeometry.normalUniformizingCoordinates ν z)‖ =
      ‖actualComplexNormal z‖ := by
    simp only [actualComplexNormal_value,LinearIsometryEquiv.norm_map,h,
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm]
  have h0 : actualComplexNormal (ASDGeometry.normalUniformizingCoordinates ν z) = 0 ↔
      actualComplexNormal z = 0 := by rw [← norm_eq_zero,hn,norm_eq_zero]
  simp only [cutoffEta,h0,hn]

private def tangentBorel {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P] : Prop :=
  ∀ a : P,
    @Measurable P (E4 →L[ℝ] E4) (borel P) (borel (E4 →L[ℝ] E4))
      (fun q => ((trivializationAt E4 (TangentSpace (𝓡 4) (M := P)) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt E4 (TangentSpace (𝓡 4) (M := P)) q).symmL ℝ q))

private def gradDensity {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    (g : SmoothMetric (n := 4) P) (f : P → ℝ) (q : P) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i : Fin 4, (mvfderiv (𝓡 4) f q (CovariantSobolev.metricFrame g q i))^2)

set_option linter.style.haveILetI false in
private theorem gradDensity_measurable
    {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    [SecondCountableTopology P] (g : SmoothMetric (n := 4) P) (hB : tangentBorel (P := P))
    (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) :
    @Measurable P ℝ≥0∞ (borel P) inferInstance (gradDensity g f) := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  have hD := original_actual_preferred_scalar_differential_coefficients_measurable g hB f hf
  exact ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum Finset.univ (fun i _ => ((measurable_pi_apply i).comp hD).pow_const 2))

private theorem gradDensity_zero_of_germ
    {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    (g : SmoothMetric (n := 4) P) (f : P → ℝ) (q : P)
    (hf : f =ᶠ[𝓝 q] (fun _ : P => (0 : ℝ))) : gradDensity g f q = 0 := by
  unfold gradDensity
  rw [original_mvfderiv_eq_of_scalar_germ hf]
  simp only [mvfderiv,mfderiv_const,ContinuousLinearMap.comp_zero,zero_apply,
    zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,ENNReal.ofReal_zero]

run_cmd recordBoundary "LITERAL_RADIAL_PLATEAU_AND_NATIVE_GRADIENT_ENERGY_DECL_DONE"

set_option linter.style.haveILetI false in
private theorem single_axis_capacity_patch
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let X := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    tangentBorel (P := P) →
    ∀ s : Completion.Surface disk,
      ∃ (O : Set X) (c : ℕ → X → ℝ),
        IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c n) ∧
          ∀ x, 0 ≤ c n x ∧ c n x ≤ 1) ∧
        (∀ n, ∀ x ∈ O ∩ range (Completion.surfaceMap disk), c n =ᶠ[𝓝 x] (fun _ => 1)) ∧
        (∀ p : P, ∀ᶠ n in atTop, c n p.val = 0) ∧
        (∀ n, ∫⁻ p, gradDensity S.metricData.metric (fun q : P => c n q.val) p ∂S.measure ≠ ⊤) ∧
        Tendsto (fun n => ∫⁻ p, gradDensity S.metricData.metric (fun q : P => c n q.val) p ∂S.measure)
          atTop (𝓝 0) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hB s
  let C := S.metricData.normalCharts s
  let x₀ := Completion.surfaceMap disk s
  have hx₀ : x₀ ∈ C.chart.target := hS.metric.2.1.1 s
  let a := C.chart.symm x₀
  have has : a ∈ C.chart.source := C.chart.map_target hx₀
  have ha₀ : C.chart a = x₀ := C.chart.right_inv hx₀
  have ha₂ : a 2 = 0 ∧ a 3 = 0 := (C.surface_iff a has).mp (ha₀ ▸ mem_range_self s)
  have ha : ASDGeometry.normalProjection a = 0 := (original_normal_projection_zero_iff a).mpr ha₂
  obtain ⟨δ,hδ,hδs⟩ := Metric.mem_nhds_iff.mp (C.chart.open_source.mem_nhds has)
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  let Q := Metric.closedBall a r
  have hQ : IsCompact Q := isCompact_closedBall a r
  have hQs : Q ⊆ C.chart.source := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδs
  let Kc := C.chart '' Q
  have hKc : IsCompact Kc := hQ.image_of_continuousOn (C.chart.continuousOn.mono hQs)
  let O := C.chart '' Metric.ball a (r/2)
  have hOs : Metric.ball a (r/2) ⊆ C.chart.source :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hQs
  have hO : IsOpen O := C.chart.isOpen_image_of_subset_source Metric.isOpen_ball hOs
  let b := radialPlateau a r
  let f : ℕ → E4 → ℝ := fun n z => b z * (1-cutoffEta n (actualComplexNormal z))
  obtain ⟨hfs,hfFinite,hfLimit⟩ := cutoff_patch_model_energy Q hQ b
    (radialPlateau_smooth a r) (radialPlateau_bounds a r)
  let c (n : ℕ) (x : X) := if x ∈ C.chart.target then f n (C.chart.symm x) else 0
  have hGerm (n : ℕ) {x : X} (hx : x ∈ C.chart.target) :
      c n =ᶠ[𝓝 x] f n ∘ C.chart.symm := by
    filter_upwards [C.chart.open_target.mem_nhds hx] with y hy
    exact ite_eq_left hy
  have hZero (n : ℕ) {x : X} (hx : x ∉ Kc) : c n x = 0 := by
    by_cases ht : x ∈ C.chart.target
    · rw [show c n x = f n (C.chart.symm x) from ite_eq_left ht]
      have hn : C.chart.symm x ∉ Q := fun h => hx ⟨_,h,C.chart.right_inv ht⟩
      change radialPlateau a r (C.chart.symm x) * _ = 0
      rw [radialPlateau_zero hr hn,zero_mul]
    · exact ite_eq_right ht
  have hcs (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c n) := by
    intro x
    by_cases hx : x ∈ C.chart.target
    · exact (((hfs n).contDiffAt.contMDiffAt).comp x
          (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hx))).congr_of_eventuallyEq
        (hGerm n hx)
    · have hx' : x ∉ Kc := fun ⟨z,hz,hzx⟩ => hx (hzx ▸ C.chart.map_source (hQs hz))
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      exact hZero n hy
  obtain ⟨_,_,hη⟩ := original_log_profile
  have hBounds (n : ℕ) (x : X) : 0 ≤ c n x ∧ c n x ≤ 1 := by
    by_cases hx : x ∈ C.chart.target
    · rw [show c n x = f n (C.chart.symm x) from ite_eq_left hx]
      have hb := radialPlateau_bounds a r (C.chart.symm x)
      have he := (hη n).2.1 (actualComplexNormal (C.chart.symm x))
      exact ⟨mul_nonneg hb.1 (sub_nonneg.mpr he.2),
        (mul_le_mul hb.2 (show 1-cutoffEta n (actualComplexNormal (C.chart.symm x)) ≤ 1 by linarith [he.1])
          (sub_nonneg.mpr he.2) zero_le_one).trans_eq (one_mul 1)⟩
    · simp only [c,ite_eq_right hx,le_refl,zero_le_one,and_self]
  have hOne (n : ℕ) (x : X) (hx : x ∈ O ∩ range (Completion.surfaceMap disk)) :
      c n =ᶠ[𝓝 x] (fun _ => 1) := by
    obtain ⟨z,hz,rfl⟩ := hx.1
    have hzS := hOs hz
    have hxT := C.chart.map_source hzS
    have hn : actualComplexNormal z = 0 := by
      rw [actualComplexNormal_value,(original_normal_projection_zero_iff z).mpr ((C.surface_iff z hzS).mp hx.2),map_zero]
    have hN : Tendsto (fun y : X => actualComplexNormal (C.chart.symm y)) (𝓝 (C.chart z)) (𝓝 0) := by
      have hC := C.chart.symm.continuousOn.continuousAt (C.chart.open_target.mem_nhds hxT)
      have h := actualComplexNormal.continuous.continuousAt.comp hC
      have hval : actualComplexNormal (C.chart.symm (C.chart z)) = 0 :=
        (congrArg actualComplexNormal (C.chart.left_inv hzS)).trans hn
      simpa only [Function.comp_def,hval] using h.tendsto
    filter_upwards [hO.mem_nhds (show C.chart z ∈ O from ⟨z,hz,rfl⟩),
      hN (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (pow_pos (cutoffEpsilon_pos n) 2)))] with y hy hηy
    obtain ⟨w,hw,rfl⟩ := hy
    have hwS := hOs hw
    have hwT := C.chart.map_source hwS
    rw [show c n (C.chart w) = f n (C.chart.symm (C.chart w)) from ite_eq_left hwT,
      C.chart.left_inv hwS]
    have hNorm : ‖actualComplexNormal w‖ ≤ (cutoffEpsilon n)^2 := by
      change actualComplexNormal (C.chart.symm (C.chart w)) ∈
        Metric.ball (0 : ℂ) ((cutoffEpsilon n)^2) at hηy
      rw [C.chart.left_inv hwS,Metric.mem_ball,dist_zero_right] at hηy
      exact hηy.le
    simp only [f,b,radialPlateau_one hr (Metric.ball_subset_closedBall hw),
      (hη n).2.2.1 _ hNorm,sub_zero,one_mul]
  have hEv (p : P) : ∀ᶠ n in atTop, c n p.val = 0 := by
    by_cases hp : p.val ∈ C.chart.target
    · let z := C.chart.symm p.val
      have hn : ASDGeometry.normalProjection z ≠ 0 := by
        intro h
        apply p.property
        exact (C.chart.right_inv hp) ▸
          ((C.surface_iff z (C.chart.map_target hp)).mpr ((original_normal_projection_zero_iff z).mp h))
      filter_upwards [cutoffEta_eventually_one _ (actualComplexNormal_ne_zero hn)] with n h
      simp only [c,ite_eq_left hp,f,show C.chart.symm p.val = z from rfl,h,sub_self,mul_zero]
    · exact Eventually.of_forall (fun n => ite_eq_right hp)
  refine ⟨O,c,hO,⟨a,Metric.mem_ball_self (half_pos hr),ha₀⟩,fun n => ⟨hcs n,hBounds n⟩,hOne,hEv,?_⟩
  let φ (n : ℕ) (q : P) := c n q.val
  have hφ (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (φ n) :=
    (hcs n).comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  let F (n : ℕ) := gradDensity S.metricData.metric (φ n)
  have hFm (n : ℕ) : Measurable (F n) :=
    gradDensity_measurable S.metricData.metric hB _ (hφ n)
  have hFzero (n : ℕ) (p : P) (hp : p.val ∉ Kc) : F n p = 0 := by
    apply gradDensity_zero_of_germ
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (hKc.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    exact hZero n hq
  have hL (n : ℕ) (z : ASDAdjoint.OffAxisSource (G := G) ν C) :
      φ n (ASDAdjoint.coverPoint ν C z) = f n z.val := by
    have ht := C.chart.map_source z.property.1
    change c n (C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val)) = _
    rw [show c n (C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val)) =
      f n (C.chart.symm (C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val))) from ite_eq_left ht,
      C.chart.left_inv z.property.1]
    simp only [f,b,radialPlateau_cover ν ha,cutoffEta_cover]
  obtain ⟨gc,hgc⟩ := same_original_normal_cover_has_smooth_metric G ν S.metricData hS.metric s
  obtain ⟨A,hA,hAb⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact gc Q hQ
  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (original_cone_volume_density_continuous ν
    (S.metricData.surfaceMetrics s)).continuousOn
  let D : ℝ≥0∞ := ENNReal.ofReal ((max M 0)*(4*A^2))
  have hPoint (n : ℕ) (z : ASDAdjoint.OffAxisSource (G := G) ν C) (hz : z.val ∈ Q) :
      F n (ASDAdjoint.coverPoint ν C z) ≤ ENNReal.ofReal ((4*A^2)*‖fderiv ℝ (f n) z.val‖^2) := by
    obtain ⟨e,U,hU,hzU,hUO,_,he,heS,heI,heM⟩ :=
      original_complement_cover_local_metric_data G (Nat.ne_of_gt hS.metric.1) C
        S.metricData.metric gc hgc z
    let q := ASDAdjoint.coverPoint ν C z
    have heq : e z.val = q := he z hzU
    have hG : f n =ᶠ[𝓝 z.val] (φ n) ∘ e := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      change f n w = φ n (e w)
      rw [he ⟨w,hUO hw⟩ hw]
      exact (hL n ⟨w,hUO hw⟩).symm
    have hfD := original_mvfderiv_eq_of_scalar_germ hG
    rw [mvfderiv_eq_fderiv,mvfderiv_comp_of_eq
      ((hφ n).contMDiffAt (x := q) |>.mdifferentiableAt (by simp))
      ((heS z.val hzU).mdifferentiableAt (by simp)) heq] at hfD
    have hcoeff (i : Fin 4) :
        ‖mvfderiv (𝓡 4) (φ n) q (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤
          A * ‖fderiv ℝ (f n) z.val‖ := by
      let v := CovariantSobolev.metricFrame S.metricData.metric q i
      let v' : TangentSpace (𝓡 4) (e z.val) := (show E4 from v)
      obtain ⟨u,hu⟩ := (heI z.val hzU).surjective v'
      let u' := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val u
      have hUnit : gc.tensor z.val u u ≤ 1 := by
        rw [heM z.val hzU u u,hu]
        have hl := original_preferred_metric_frame_has_native_unit_length S.metricData.metric q i
        change S.metricData.metric.tensor (e z.val) (show E4 from v) (show E4 from v) ≤ 1
        rw [heq]
        exact hl.le
      have hu' : ‖u'‖ ≤ A := hAb z.val hz u' (by simpa only [u',ContinuousLinearEquiv.symm_apply_apply] using hUnit)
      have ha := congrArg (fun l => l u) hfD
      have hval : fderiv ℝ (f n) z.val u' = mvfderiv (𝓡 4) (φ n) q v := by
        have h₁ : fderiv ℝ (f n) z.val u' = mvfderiv (𝓡 4) (φ n) (e z.val) v' := by
          simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hu,u'] using ha
        exact h₁.trans (congrArg (fun p : P =>
          mvfderiv (𝓡 4) (φ n) p (show E4 from v)) heq)
      rw [← hval]
      exact ((fderiv ℝ (f n) z.val).le_opNorm u').trans
        ((mul_le_mul_of_nonneg_left hu' (norm_nonneg _)).trans_eq (mul_comm _ _))
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _i : Fin 4, (A*‖fderiv ℝ (f n) z.val‖)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs,← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoeff i) 2
      _ = _ := by simp; ring
  have hp : ∃ p : P, True := by
    let z := a + (r/2) • EuclideanSpace.basisFun (Fin 4) ℝ 2
    have hz : z ∈ Q := by
      rw [show Q = Metric.closedBall a r from rfl,Metric.mem_closedBall,dist_eq_norm]
      dsimp only [z]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hr),
        (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one, mul_one]
      exact half_le_self hr.le
    have hn : z 2 ≠ 0 := by
      change a 2 + (r/2) * (EuclideanSpace.basisFun (Fin 4) ℝ 2 : E4) 2 ≠ 0
      simpa only [ha₂.1,zero_add,EuclideanSpace.basisFun_apply, PiLp.ofLp_single,Pi.single_eq_same,mul_one]
        using (half_pos hr).ne'
    exact ⟨ASDGeometry.normalChartPoint G C z (hQs hz) (fun h => hn h.1),trivial⟩
  obtain ⟨p₀,_⟩ := hp
  let e := originalComplementAdaptedChart G C p₀
  have hKtarget (p : P) (hp : p.val ∈ Kc) : p ∈ e.target := by
    obtain ⟨z,hz,hzp⟩ := hp
    have hn : ASDGeometry.normalProjection z ≠ 0 := by
      intro h
      exact p.property (hzp ▸ (C.surface_iff z (hQs hz)).mpr ((original_normal_projection_zero_iff z).mp h))
    have hze : z ∈ e.source := by
      rw [show e = originalComplementAdaptedChart G C p₀ from rfl,original_complement_adapted_chart_source]
      exact ⟨hQs hz,hn⟩
    have hep : e z = p := Subtype.ext
      ((original_complement_adapted_chart_value G C p₀ z hze).trans hzp)
    exact hep ▸ e.map_source hze
  have hInt (n : ℕ) :
      (∫⁻ p, F n p ∂S.measure) ≤
        D * ∫⁻ z in Q, ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2) := by
    let fF : E4 → ℝ≥0∞ := fun z =>
      if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C then F n (ASDAdjoint.coverPoint ν C ⟨z,hz⟩) else 0
    have hEq : (∫⁻ p, F n p ∂S.measure) = ∫⁻ p in e.target, F n p ∂S.measure := by
      rw [← lintegral_indicator e.open_target.measurableSet]
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ e.target
      · exact (Set.indicator_of_mem hp _).symm
      · rw [Set.indicator_of_notMem hp]
        exact hFzero n p (fun h => hp (hKtarget p h))
    rw [hEq,← original_cover_same_native_weighted_lintegral G ν hS.metric.1 S.metricData
      hS.metric.2.1 S.measure hS.volume s p₀ (F n) (hFm n).aemeasurable fF (fun z => dite_eq_left z.property)]
    calc
      _ ≤ ∫⁻ z in ASDGeometry.uniformizingSource G ν C,
          Q.indicator (fun z => D * ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2)) z := by
        apply setLIntegral_mono' (ASDGeometry.uniformizingSource_isOpen G ν C).measurableSet
        intro z hz
        by_cases hOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C
        · let z₀ : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨z,hOff⟩
          have hzval : (ASDAdjoint.coverPoint ν C z₀).val ∈ Kc ↔ z ∈ Q := by
            change C.chart (ASDGeometry.normalUniformizingCoordinates ν z) ∈ C.chart '' Q ↔ z ∈ Q
            have hNorm : ASDGeometry.normalUniformizingCoordinates ν z ∈ Q ↔ z ∈ Q := by
              simp only [Q,Metric.mem_closedBall,original_normal_uniformizing_dist_from_axis ν a z ha]
            refine ⟨?_, fun h => ⟨_,hNorm.mpr h,rfl⟩⟩
            rintro ⟨w,hw,hwEq⟩
            exact hNorm.mp ((C.chart.injOn (hQs hw) hz hwEq) ▸ hw)
          by_cases hQz : z ∈ Q
          · rw [Set.indicator_of_mem hQz,show fF z = F n (ASDAdjoint.coverPoint ν C z₀) from dite_eq_left hOff]
            apply (mul_le_mul_of_nonneg_left (hPoint n z₀ hQz) zero_le).trans
            have hm : ρ z ≤ max M 0 := by
              exact (le_abs_self _).trans ((hM z hQz).trans (le_max_left _ _))
            rw [show ENNReal.ofReal ((4*A^2)*‖fderiv ℝ (f n) z‖^2) =
              ENNReal.ofReal (4*A^2)*ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2) from
                ENNReal.ofReal_mul (by positivity)]
            dsimp only [D]
            rw [ENNReal.ofReal_mul (le_max_right _ _),← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hm) zero_le) zero_le
          · rw [show fF z = F n (ASDAdjoint.coverPoint ν C z₀) from dite_eq_left hOff,
              hFzero n _ (fun h => hQz (hzval.mp h)),mul_zero]
            exact zero_le
        · rw [show fF z = 0 from dite_eq_right hOff,mul_zero]
          exact zero_le
      _ ≤ ∫⁻ z, Q.indicator (fun z => D * ENNReal.ofReal (‖fderiv ℝ (f n) z‖^2)) z :=
        setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [lintegral_indicator hQ.measurableSet,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ⟨fun n => ne_of_lt ((hInt n).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfFinite n)))),?_⟩
  have hT := ENNReal.Tendsto.const_mul hfLimit (Or.inr (show D ≠ ⊤ from ENNReal.ofReal_ne_top))
  rw [mul_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le) hInt

run_cmd recordBoundary "SINGLE_ORIGINAL_AXIS_PATCH_CAPACITY_DECL_DONE"

private theorem gradDensity_complement
    {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    (g : SmoothMetric (n := 4) P) (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (q : P) :
    gradDensity g (fun p => 1-f p) q = gradDensity g f q := by
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun _ : P => (1 : ℝ)) q := mdifferentiableAt_const
  have hd := mvfderiv_sub hc (hf.mdifferentiableAt (x := q) (by simp))
  unfold gradDensity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (mvfderiv (𝓡 4) ((fun _ : P => (1 : ℝ)) - f) q _)^2 = _
  simp only [hd,mvfderiv_const,zero_sub]
  change (-(mvfderiv (𝓡 4) f q (CovariantSobolev.metricFrame g q i)))^2 = _
  ring

private theorem gradDensity_mul_le
    {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    (g : SmoothMetric (n := 4) P) (f h : P → ℝ) (q : P)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ h)
    (hf01 : 0 ≤ f q ∧ f q ≤ 1) (hh01 : 0 ≤ h q ∧ h q ≤ 1) :
    gradDensity g (f*h) q ≤ 2 * (gradDensity g f q + gradDensity g h q) := by
  have hd := mvfderiv_mul (hf.mdifferentiableAt (x := q) (by simp))
    (hh.mdifferentiableAt (x := q) (by simp))
  unfold gradDensity
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hTwo (x : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  rw [hTwo,← Finset.sum_add_distrib,Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i _
  let a := mvfderiv (𝓡 4) f q (CovariantSobolev.metricFrame g q i)
  let b := mvfderiv (𝓡 4) h q (CovariantSobolev.metricFrame g q i)
  have he : mvfderiv (𝓡 4) (f*h) q (CovariantSobolev.metricFrame g q i) =
      f q*b + h q*a := by
    simp only [hd,a,b,add_apply,smul_apply,smul_eq_mul]
  rw [he]
  change (f q*b + h q*a)^2 ≤ 2*(a^2+b^2)
  have hf2 : (f q)^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hf01.1 hf01.2 2
  have hh2 : (h q)^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hh01.1 hh01.2 2
  have h₁ := mul_le_mul_of_nonneg_right hf2 (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right hh2 (sq_nonneg a)
  nlinarith only [h₁,h₂,sq_nonneg (f q*b-h q*a)]

set_option linter.style.haveILetI false in
private theorem finite_cutoff_energy
    {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    [SecondCountableTopology P] (g : SmoothMetric (n := 4) P) (hB : tangentBorel (P := P))
    (μ : @Measure P (borel P)) {ι : Type*} (t : Finset ι) (c : ι → ℕ → P → ℝ)
    (hs : ∀ i n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c i n))
    (hb : ∀ i n p, 0 ≤ c i n p ∧ c i n p ≤ 1)
    (hfin : ∀ i n, ∫⁻ p, gradDensity g (c i n) p ∂μ ≠ ⊤)
    (ht : ∀ i, Tendsto (fun n => ∫⁻ p, gradDensity g (c i n) p ∂μ) atTop (𝓝 0)) :
    let χ := fun n p => ∏ i ∈ t, (1-c i n p);
    (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧ ∀ p, 0 ≤ χ n p ∧ χ n p ≤ 1) ∧
    (∀ n, ∫⁻ p, gradDensity g (χ n) p ∂μ ≠ ⊤) ∧
    Tendsto (fun n => ∫⁻ p, gradDensity g (χ n) p ∂μ) atTop (𝓝 0) := by
  classical
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hz (p : P) : gradDensity g (fun _ => 1) p = 0 := by
      unfold gradDensity
      simp [mvfderiv,mfderiv_const]
    refine ⟨fun n => ⟨contMDiff_const,fun _ => ⟨zero_le_one,le_refl _⟩⟩,?_,?_⟩
    · intro n
      simpa only [hz,lintegral_zero] using ENNReal.zero_ne_top
    · simpa only [hz,lintegral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  | @insert i t hit ih =>
    dsimp only at ih ⊢
    obtain ⟨htsm,htfin,htlim⟩ := ih
    let f (n : ℕ) (p : P) : ℝ := 1-c i n p
    let h (n : ℕ) (p : P) : ℝ := ∏ j ∈ t, (1-c j n p)
    have hf (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f n) :=
      contMDiff_const.sub (hs i n)
    have hf01 (n : ℕ) (p : P) : 0 ≤ f n p ∧ f n p ≤ 1 :=
      ⟨sub_nonneg.mpr (hb i n p).2,by dsimp only [f]; linarith [(hb i n p).1]⟩
    have hχ (n : ℕ) : (fun p => ∏ j ∈ insert i t, (1-c j n p)) = f n*h n := by
      funext p
      exact Finset.prod_insert hit
    simp_rw [hχ]
    have he (n : ℕ) :
        (∫⁻ p, gradDensity g (f n * h n) p ∂μ) ≤
          2*((∫⁻ p, gradDensity g (c i n) p ∂μ) + ∫⁻ p,gradDensity g (h n) p ∂μ) := by
      calc
        _ ≤ ∫⁻ p, 2*(gradDensity g (f n) p + gradDensity g (h n) p) ∂μ :=
          lintegral_mono fun p => gradDensity_mul_le g (f n) (h n) p (hf n) (htsm n).1
            (hf01 n p) ((htsm n).2 p)
        _ = _ := by
          rw [lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤),
            lintegral_add_left (gradDensity_measurable g hB _ (hf n))]
          congr 2
          exact lintegral_congr (gradDensity_complement g (c i n) (hs i n))
    refine ⟨fun n => ⟨(hf n).mul (htsm n).1, fun p => by
      rw [Finset.prod_insert hit]
      exact ⟨mul_nonneg (hf01 n p).1 ((htsm n).2 p).1,
        (mul_le_mul_of_nonneg_right (hf01 n p).2 ((htsm n).2 p).1).trans
          ((one_mul _).le.trans ((htsm n).2 p).2)⟩⟩,
      fun n => ne_of_lt ((he n).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (by simp) (ENNReal.add_ne_top.mpr ⟨hfin i n,htfin n⟩)))),?_⟩
    have hh := (ht i).add htlim
    rw [add_zero] at hh
    have ht₂ := ENNReal.Tendsto.const_mul hh (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at ht₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht₂ (fun _ => zero_le) he

set_option linter.style.haveILetI false in
private theorem actual_compact_axis_capacity
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let X := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    tangentBorel (P := P) →
    ∀ K₀ : Set X, IsCompact K₀ →
    ∃ χ : ℕ → X → ℝ,
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧ ∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n, ∀ x ∈ K₀ ∩ range (Completion.surfaceMap disk), χ n =ᶠ[𝓝 x] (fun _ => 0)) ∧
      (∀ p : P, ∀ᶠ n in atTop, χ n p.val = 1) ∧
      (∀ n, ∫⁻ p, gradDensity S.metricData.metric (fun q : P => χ n q.val) p ∂S.measure ≠ ⊤) ∧
      Tendsto (fun n => ∫⁻ p, gradDensity S.metricData.metric (fun q : P => χ n q.val) p ∂S.measure)
        atTop (𝓝 0) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  dsimp only
  intro hB K₀ hK₀
  choose O c hc using single_axis_capacity_patch S hS hB
  let Z := range (Completion.surfaceMap disk)
  have hcover : K₀ ∩ Z ⊆ ⋃ s, O s := by
    rintro x ⟨_,s,rfl⟩
    exact mem_iUnion.mpr ⟨s,(hc s).2.1⟩
  obtain ⟨t,ht⟩ := (hK₀.inter_right G.surfaceClosed).elim_finite_subcover O
    (fun s => (hc s).1) hcover
  let χ (n : ℕ) (x : X) := ∏ i ∈ t, (1-c i n x)
  have hcs (i : Completion.Surface disk) (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c i n) :=
    ((hc i).2.2.1 n).1
  have hb (i : Completion.Surface disk) (n : ℕ) (x : X) : 0 ≤ c i n x ∧ c i n x ≤ 1 :=
    ((hc i).2.2.1 n).2 x
  have hχS (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) :=
    contMDiff_finsetProd (t := t) fun i _ => contMDiff_const.sub (hcs i n)
  have hχB (n : ℕ) (x : X) : 0 ≤ χ n x ∧ χ n x ≤ 1 := by
    refine ⟨Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hb i n x).2), ?_⟩
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
      (fun i _ => sub_nonneg.mpr (hb i n x).2) (g := fun _ => (1 : ℝ))
      (fun i _ => by linarith [(hb i n x).1])
  have hχZero (n : ℕ) (x : X) (hx : x ∈ K₀ ∩ Z) : χ n =ᶠ[𝓝 x] fun _ => 0 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit,hiO⟩ := mem_iUnion.mp hi
    filter_upwards [(hc i).2.2.2.1 n x ⟨hiO,hx.2⟩] with y hy
    dsimp only [χ]
    exact Finset.prod_eq_zero hit (sub_eq_zero.mpr (show c i n y = 1 from hy).symm)
  have hχEv (p : P) : ∀ᶠ n in atTop, χ n p.val = 1 := by
    have h := (Filter.eventually_all_finset t).mpr (fun i (_ : i ∈ t) => (hc i).2.2.2.2.1 p)
    filter_upwards [h] with n hn
    exact Finset.prod_eq_one (fun i hi => by simp only [hn i hi,sub_zero])
  obtain ⟨_,hfin,hlim⟩ := finite_cutoff_energy S.metricData.metric hB S.measure t
    (fun i n (p : P) => c i n p.val)
    (fun i n => (hcs i n).comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)))
    (fun i n p => hb i n p.val) (fun i => (hc i).2.2.2.2.2.1)
    (fun i => (hc i).2.2.2.2.2.2)
  exact ⟨χ,fun n => ⟨hχS n,hχB n⟩,hχZero,hχEv,hfin,hlim⟩

run_cmd recordBoundary "FINITE_ORIGINAL_AMBIENT_AXIS_PATCH_PRODUCT_DECL_DONE"

set_option linter.style.haveILetI false in
private theorem same_scalar_fiber_value_bounded_on_ambient_compact
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let X := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
      ∀ K₀ : Set X, IsCompact K₀ →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ p : P, p.val ∈ K₀ → ‖T p 0‖ ≤ B := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  dsimp only
  intro T hT hOrb K₀ hK₀
  let σ : ASDAdjoint.Section S.bundle := fun p => T p 0
  have hσ := original_smooth_scalar_tensor_has_smooth_native_section S.bundle S.adjoint T hT
  have hLoc (x : X) :
      ∃ (U : Set X) (M : ℝ), IsOpen U ∧ x ∈ U ∧ 0 ≤ M ∧
        ∀ p : P, p.val ∈ U → ‖T p 0‖ ≤ M := by
    by_cases hx : x ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hx
      let C := S.atlas.charts s
      have hxT : Completion.surfaceMap disk s ∈ C.chart.chart.target := by
        rw [hS.atlasReduction.1 s]
        exact hS.metric.2.1.1 s
      obtain ⟨a,r,U,_,_,hQ,hQU,hU,hxU,hUread⟩ :=
        original_axis_point_has_compact_normal_source_neighborhood G (Nat.ne_of_gt hS.metric.1)
          C.chart (Completion.surfaceMap disk s) hxT (mem_range_self s)
      obtain ⟨F,hF,hRead,_⟩ := hOrb s
      letI := originalCoverAdjointNormedGroup
      letI := originalCoverAdjointNormedSpace
      letI := originalCoverTensorNormedGroup (p := 0)
      letI := originalCoverTensorNormedSpace (p := 0)
      obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (hF.continuousOn.mono hQU)
      refine ⟨U,max M 0,hU,hxU,le_max_right _ _,?_⟩
      intro p hp
      obtain ⟨z,hz,he⟩ := hUread p.val hp
      have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart :=
        ⟨hQU hz, fun hh => p.property (he ▸ hh)⟩
      let w : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
      have hp' : ASDAdjoint.coverPoint ν C.chart w = p := Subtype.ext he
      have hRead0 := congrArg (fun v => ‖v‖) (hRead w (0 : Fin 0 → E4))
      rw [(C.fiberIsometry w).norm_map] at hRead0
      have h0 : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart w ((0 : Fin 0 → E4) i)) = 0 :=
        Subsingleton.elim _ _
      rw [h0] at hRead0
      have hSame := congrArg (fun q : P => ‖T q 0‖) hp'
      calc
        _ = ‖F z (0 : Fin 0 → E4)‖ := (hRead0.trans hSame).symm
        _ ≤ ‖F z‖ := by simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] using
          (F z).le_opNorm (0 : Fin 0 → E4)
        _ ≤ _ := (hM z hz).trans (le_max_left _ _)
    · let p : P := ⟨x,hx⟩
      let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) p
      let f (q : P) := (e (⟨q, σ q⟩ : TotalSpace ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle))).2
      have hfp : ContinuousAt f p := by
        apply continuous_snd.continuousAt.comp
        exact (e.continuousOn.continuousAt (e.open_source.mem_nhds
          (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ p)))).comp hσ.continuous.continuousAt
      have hbound : {q : P | ‖f q‖ < ‖f p‖ + 1} ∈ 𝓝 p :=
        hfp.norm (Iio_mem_nhds (by linarith))
      obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp
        (inter_mem hbound (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p)))
      refine ⟨Subtype.val '' V,‖f p‖ + 1,
        G.complementOpen.isOpen.isOpenMap_subtype_val V hVo,⟨p,hpV,rfl⟩,by positivity,?_⟩
      intro q hq
      obtain ⟨q',hq',hqq⟩ := hq
      have hqq' : q' = q := Subtype.ext hqq
      subst q'
      have hb := hV hq'
      have hxiso := original_actual_native_adjoint_trivialization_preserves_original_fiber_norm
        S.bundle S.adjoint p q hb.2 (σ q)
      simp only [Trivialization.continuousLinearEquivAt_apply] at hxiso
      exact hxiso ▸ hb.1.le
  choose U M hU hX hM hB using hLoc
  obtain ⟨t,ht⟩ := hK₀.elim_finite_subcover U hU (fun x _ => mem_iUnion.mpr ⟨x,hX x⟩)
  refine ⟨∑ x ∈ t, M x,Finset.sum_nonneg (fun x _ => hM x),?_⟩
  intro p hp
  obtain ⟨x,hx⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨hxt,hxp⟩ := mem_iUnion.mp hx
  exact (hB x p hxp).trans (Finset.single_le_sum (fun y _ => hM y) hxt)

private theorem scalar_cut_tends_in_original_L2
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure P) (χ : ℕ → P → ℝ) (hχ : ∀ n, Measurable (χ n))
    (h01 : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1)
    (hOne : ∀ p, ∀ᶠ n in atTop, χ n p = 1)
    (f : P → F) (hf : MemLp f 2 μ) :
    (∀ n, MemLp (fun p => χ n p • f p) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun p => (χ n p-1) • f p) 2 μ) atTop (𝓝 0) := by
  have hM (n : ℕ) : AEStronglyMeasurable (fun p => χ n p • f p) μ :=
    (hχ n).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hMP (n : ℕ) : MemLp (fun p => χ n p • f p) 2 μ := by
    apply hf.of_le_mul (c := 1) (hM n)
    exact Eventually.of_forall fun p => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h01 n p).1]
      exact mul_le_mul_of_nonneg_right (h01 n p).2 (norm_nonneg _)
  refine ⟨hMP,?_⟩
  let E (n : ℕ) (p : P) := (χ n p-1) • f p
  have hS (n : ℕ) : AEStronglyMeasurable (E n) μ :=
    ((hχ n).sub_const 1).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hI : (∫⁻ p, ENNReal.ofReal (‖f p‖^2) ∂μ) ≠ ⊤ :=
    by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      ((hasFiniteIntegral_iff_norm _).mp
        (hf.integrable_norm_pow (by norm_num)).hasFiniteIntegral).ne
  have hB (n : ℕ) : (fun p => ENNReal.ofReal (‖E n p‖^2)) ≤ᵐ[μ]
      (fun p => ENNReal.ofReal (‖f p‖^2)) := by
    apply Eventually.of_forall
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hn : |χ n p-1| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · linarith [(h01 n p).1]
      · linarith [(h01 n p).2]
    rw [show ‖E n p‖ = |χ n p-1| * ‖f p‖ by simp only [E,norm_smul,Real.norm_eq_abs]]
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  have hP : ∀ᵐ p ∂μ, Tendsto (fun n => ENNReal.ofReal (‖E n p‖^2)) atTop
      (𝓝 ((0 : P → ℝ≥0∞) p)) := by
    apply Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [hOne p] with n hn
    simp only [E,hn,sub_self,zero_smul,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero,Pi.zero_apply]
  have hD := tendsto_lintegral_of_dominated_convergence'
    (fun p => ENNReal.ofReal (‖f p‖^2))
    (fun n => ((hS n).norm.aemeasurable.pow_const 2).ennreal_ofReal)
    hB hI hP
  simp only [Pi.zero_apply,lintegral_zero] at hD
  have hroot := ((ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto 0).comp hD
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hroot
  apply hroot.congr'
  apply Eventually.of_forall
  intro n
  change (∫⁻ p, ENNReal.ofReal (‖E n p‖ ^ 2) ∂μ) ^ (1/2:ℝ) = eLpNorm (E n) 2 μ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hS n)]
  simp only [ENNReal.toReal_ofNat, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two]

run_cmd recordBoundary "SAME_SCALAR_FIBER_BOUND_AND_NATIVE_L2_DOMINATED_LIMIT_DECL_DONE"

set_option linter.style.haveILetI false in
private theorem actual_scalar_cut_has_same_smooth_full_axis_extension
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let X := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (χ : X → ℝ),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ∀ (Q : Set X), IsClosed Q → Disjoint Q (range (Completion.surfaceMap disk)) →
        (∀ p : P, p.val ∉ Q → χ p.val • T p 0 = 0) →
        let V : ASDAdjoint.CovariantTensor S.bundle 0 := fun p => χ p.val • T p;
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V ∧
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 V := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  dsimp only
  intro T χ hT hOrb hχ Q hQ hQAxis hVzero
  let φ : P → ℝ := fun p => χ p.val
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ :=
    hχ.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  refine ⟨?_,?_⟩
  · intro q index
    have hs : ContDiffOn ℝ ∞ (φ ∘ (extChartAt (𝓡 4) q).symm)
        (extChartAt (𝓡 4) q).target :=
      (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    apply ((hs.mono inter_subset_left).smul (hT q index)).congr
    intro z hz
    exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).linear ℝ hz.2).2 _ _
  · intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let e := ASDGeometry.uniformizingMap G ν C.chart
    obtain ⟨f,hf,hRead,hDeck⟩ := hOrb s
    let a := fun z => χ (e z) • f z
    let v := Off.indicator a
    have hAE (z : Off) : v z.val = a z.val := Set.indicator_of_mem z.property _
    have hvanish (z : E4) (hz : z ∈ U) (hN : e z ∉ Q) : v z = 0 := by
      by_cases h : z ∈ Off
      · rw [hAE ⟨z,h⟩]
        apply ContinuousMultilinearMap.ext
        intro w
        have he := hRead ⟨z,h⟩ w
        have hw : (fun i => ASDAdjoint.coverTangent ν C.chart ⟨z,h⟩ (w i)) = 0 :=
          Subsingleton.elim _ _
        rw [hw] at he
        simp only [a,smul_apply,he,← map_smul]
        change C.fiberIsometry ⟨z,h⟩ (χ (e z) • T (ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) 0) = 0
        have hv := hVzero (ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) hN
        change χ (e z) • T (ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) 0 = 0 at hv
        rw [hv,map_zero]
      · exact Set.indicator_of_notMem h _
    refine ⟨v,?_,?_,?_⟩
    · intro z hz
      by_cases hzO : z ∈ Off
      · have hn : ASDGeometry.normalProjection z ≠ 0 :=
          ((Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) z).mp hzO).2
        have hfz := hf.contDiffAt (C.uniformizing_open.mem_nhds hz)
        have heS := ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart hz hn
        have hA : ContDiffAt ℝ ∞ a z :=
          ((hχ.contMDiffAt.comp z heS).contDiffAt).smul hfz
        apply (hA.congr_of_eventuallyEq _).contDiffWithinAt
        filter_upwards [C.offAxis_open.mem_nhds hzO] with w hw
        exact hAE ⟨w,hw⟩
      · have hAxis : e z ∈ range (Completion.surfaceMap disk) := by
          by_contra h
          exact hzO ⟨hz,h⟩
        have hN : e z ∉ Q := fun h => Set.disjoint_left.mp hQAxis h hAxis
        have hc : ContinuousOn e U :=
          C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
            (fun _ hw => hw)
        have ht : ∀ᶠ w in 𝓝 z, e w ∉ Q := (hc.continuousAt (C.uniformizing_open.mem_nhds hz)).tendsto
          (hQ.isOpen_compl.mem_nhds hN)
        have hZ : v =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [C.uniformizing_open.mem_nhds hz,ht] with w hw hwN
          exact hvanish w hw hwN
        exact (contDiffAt_const.congr_of_eventuallyEq hZ).contDiffWithinAt
    · intro z w
      simp only [hAE z,a,smul_apply,hRead z w,map_smul]
      rfl
    · intro k z hz w
      have hBase : e (ASDAdjoint.deckCoordinates ν k z) = e z := C.deck_base k z hz
      have hOff : ASDAdjoint.deckCoordinates ν k z ∈ Off ↔ z ∈ Off := by
        change (_ ∈ U ∧ e (ASDAdjoint.deckCoordinates ν k z) ∉ _) ↔ (z ∈ U ∧ e z ∉ _)
        rw [hBase]
        have hUd : ASDAdjoint.deckCoordinates ν k z ∈ U := C.deck_source k z hz
        exact ⟨fun h => ⟨hz,h.2⟩,fun h => ⟨hUd,h.2⟩⟩
      by_cases hz' : z ∈ Off
      · simp only [hAE ⟨z,hz'⟩,hAE ⟨_,hOff.mpr hz'⟩,a,smul_apply,hBase,hDeck k z hz w,map_smul]
      · simp only [v,Set.indicator_of_notMem hz',Set.indicator_of_notMem (fun h => hz' (hOff.mp h)),
          zero_apply,map_zero]

private theorem product_jet_coefficients_tendsto
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (r : ℕ)
    (c : ℕ → P → Fin 4 → ℝ) (hc : ∀ n, Measurable (c n))
    (g : P → EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r)) (hg : MemLp g 2 μ)
    (B : ℝ) (_hB : 0 ≤ B) (hgb : ∀ p, ‖g p‖ ≤ B)
    (hFin : ∀ n, (∫⁻ p, ENNReal.ofReal (∑ i, (c n p i)^2) ∂μ) ≠ ⊤)
    (hLim : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (∑ i, (c n p i)^2) ∂μ) atTop (𝓝 0)) :
    let d : ℕ → P → EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) := fun n p =>
      WithLp.toLp 2 (fun idx => c n p (idx.1 0) * g p (0,idx.2));
    (∀ n, MemLp (d n) 2 μ) ∧ Tendsto (fun n => eLpNorm (d n) 2 μ) atTop (𝓝 0) := by
  intro d
  let I := (Fin 1 → Fin 4) × Fin r
  have hM (n : ℕ) : AEStronglyMeasurable (d n) μ := by
    have hCoord (idx : I) : AEMeasurable (fun p => c n p (idx.1 0) * g p (0,idx.2)) μ :=
      ((measurable_pi_apply (idx.1 0)).comp (hc n)).aemeasurable.mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : (Fin 0 → Fin 4) × Fin r => ℝ) (0,idx.2)).measurable.comp_aemeasurable
          hg.aestronglyMeasurable.aemeasurable)
    have hVec : AEMeasurable (fun p => fun idx : I => c n p (idx.1 0) * g p (0,idx.2)) μ :=
      AEMeasurable.of_eval hCoord
    exact ((PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.comp_aemeasurable hVec).aestronglyMeasurable
  let C : ℝ≥0∞ := ENNReal.ofReal ((Fintype.card I : ℝ)*B^2)
  have hP (n : ℕ) (p : P) : ENNReal.ofReal (‖d n p‖^2) ≤
      C * ENNReal.ofReal (∑ i, (c n p i)^2) := by
    dsimp only [C]
    rw [← ENNReal.ofReal_mul (by positivity),EuclideanSpace.real_norm_sq_eq]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _j : I, B^2 * (∑ i, (c n p i)^2) := by
        apply Finset.sum_le_sum
        intro j _
        have hg' : |g p (0,j.2)| ≤ B :=
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (g p) (0,j.2) :
            |g p (0,j.2)| ≤ ‖g p‖).trans (hgb p)
        have hgs := pow_le_pow_left₀ (abs_nonneg _) hg' 2
        rw [sq_abs] at hgs
        have hc' : (c n p (j.1 0))^2 ≤ ∑ i, (c n p i)^2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ _)
        change (c n p (j.1 0)*g p (0,j.2))^2 ≤ _
        rw [mul_pow,mul_comm]
        exact mul_le_mul hgs hc' (sq_nonneg _) (sq_nonneg _)
      _ = _ := by simp [mul_assoc]
  have hQ (n : ℕ) : (∫⁻ p, ENNReal.ofReal (‖d n p‖^2) ∂μ) ≤
      C * ∫⁻ p, ENNReal.ofReal (∑ i, (c n p i)^2) ∂μ := by
    exact (lintegral_mono (hP n)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hNorm (n : ℕ) : eLpNorm (d n) 2 μ =
      (∫⁻ p, ENNReal.ofReal (‖d n p‖^2) ∂μ) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hM n)]
    simp only [ENNReal.toReal_ofNat, ← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_two]
  have hMN (n : ℕ) : eLpNorm (d n) 2 μ < ⊤ := by
    rw [hNorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_of_lt ((hQ n).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFin n)))))
  have hMem (n : ℕ) : MemLp (d n) 2 μ := hMN n
  refine And.intro hMem ?_
  have hUpper := ENNReal.Tendsto.const_mul hLim (Or.inr (show C ≠ ⊤ from ENNReal.ofReal_ne_top))
  rw [mul_zero] at hUpper
  have hL := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le) hQ
  simp_rw [hNorm]
  simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using
    ((ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto 0).comp hL

run_cmd recordBoundary "SAME_CUTOFF_TENSOR_ORBIFOLD_LIFT_AND_PHYSICAL_COEFFICIENT_PRODUCT_DECL_DONE"

set_option linter.style.haveILetI false in
theorem the_same_original_compact_orbifold_scalar_core_is_a_limit_of_actual_deleted_axis_tests :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
    let jets := ASDDomains.jetMap E J S.atlas g μ A.val.val DA 0 1;
    let ambient := fun p : P => (p.val : Completion.Ambient disk);
    ∀ W : Core,
      let supp := {p : P | W.val.val p 0 ≠ 0};
      let K₀ := closure (ambient '' supp);
      IsCompact K₀ →
      ∃ (χ : ℕ → P → ℝ) (V : ℕ → Core),
        (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ n) ∧
          (∀ p : P, 0 ≤ χ n p ∧ χ n p ≤ 1) ∧
          (V n).val.val = (fun p : P => χ n p • W.val.val p) ∧
          IsCompact (closure {p : P | (V n).val.val p 0 ≠ 0}) ∧
          closure (ambient '' {p : P | (V n).val.val p 0 ≠ 0}) ⊆ K₀) ∧
        (∀ p : P, ∀ᶠ n : ℕ in atTop, χ n p = 1) ∧
        Tendsto (fun n => jets (V n)) atTop (𝓝 (jets W)) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  dsimp only
  intro hB hS A DA W hK₀
  have hB' : tangentBorel (P := P) := hB
  let F := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let T : ASDAdjoint.CovariantTensor E 0 := W.val.val
  let K₀ : Set X := closure ((Subtype.val : P → X) '' {p : P | T p 0 ≠ 0})
  have hT : CovariantSobolev.SmoothTensor F T := W.val.property.1
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T := W.property
  have hKT : IsCompact K₀ := hK₀
  have houtside (p : P) (hp : p.val ∉ K₀) : T p 0 = 0 := by
    by_contra hn
    exact hp (subset_closure ⟨p,hn,rfl⟩)
  obtain ⟨φ,hφ,hφZ,hφEv,hEnergyFin,hEnergy⟩ := actual_compact_axis_capacity S hS hB' K₀ hKT
  let χ (n : ℕ) (p : P) := φ n p.val
  have hχ (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) :=
    (hφ n).1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hχM (n : ℕ) : Measurable (χ n) := (hχ n).continuous.measurable
  have hχB (n : ℕ) (p : P) : 0 ≤ χ n p ∧ χ n p ≤ 1 := (hφ n).2 p.val
  let Q (n : ℕ) := K₀ \ (interior ((φ n) ⁻¹' ({0} : Set ℝ)))
  have hQCompact (n : ℕ) : IsCompact (Q n) := hKT.diff isOpen_interior
  have hQAxis (n : ℕ) : Disjoint (Q n) (range (Completion.surfaceMap disk)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hφZ n x ⟨hx.1,hy⟩] with y h
    exact h
  let Tn : ℕ → ASDAdjoint.CovariantTensor E 0 := fun n p => χ n p • T p
  have hTnZero (n : ℕ) (p : P) (hp : p.val ∉ Q n) : Tn n p 0 = 0 := by
    change χ n p • T p 0 = 0
    by_cases hpk : p.val ∈ K₀
    · have hpI : p.val ∈ interior ((φ n) ⁻¹' ({0} : Set ℝ)) := by
        by_contra hn
        exact hp ⟨hpk,hn⟩
      have hp0 : p.val ∈ (φ n) ⁻¹' ({0} : Set ℝ) := interior_subset hpI
      have h0 : χ n p = 0 := hp0
      rw [h0,zero_smul]
    · rw [houtside p hpk,smul_zero]
  have hTn (n : ℕ) : CovariantSobolev.SmoothTensor F (Tn n) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Tn n) :=
    actual_scalar_cut_has_same_smooth_full_axis_extension S T (φ n) hT hOrb (hφ n).1
      (Q n) (hQCompact n).isClosed (hQAxis n) (hTnZero n)
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_SMOOTH_OFF_AXIS_PRODUCT_PREPARED")
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let J1 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 1
  let Jv := fun (U : ASDAdjoint.CovariantTensor E 0) (k : ℕ) =>
    CovariantSobolev.weightedJet F g DA.val b (fun _ => 1) U k
  let f : P → J0 := Jv T 0
  let df : P → J1 := Jv T 1
  have hf : MemLp f 2 μ := W.val.property.2 (0 : Fin 2)
  have hdf : MemLp df 2 μ := W.val.property.2 (1 : Fin 2)
  let c (n : ℕ) (p : P) (i : Fin 4) := mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p i)
  have hc (n : ℕ) : Measurable (c n) :=
    original_actual_preferred_scalar_differential_coefficients_measurable g hB' _ (hχ n)
  let e (n : ℕ) (p : P) : J1 :=
    WithLp.toLp 2 (fun idx : (Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension =>
      c n p (idx.1 0) * f p (0,idx.2))
  have hNorm (p : P) : ‖f p‖ = ‖T p 0‖ := by
    exact (congrArg norm
      (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A.val.val DA 0 T hT 0 p)).trans
      (original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g p (T p))
  obtain ⟨B,hB0,hBbound⟩ := same_scalar_fiber_value_bounded_on_ambient_compact S hS T hT hOrb K₀ hKT
  have hfb (p : P) : ‖f p‖ ≤ B := by
    rw [hNorm]
    by_cases hp : p.val ∈ K₀
    · exact hBbound p hp
    · rwa [houtside p hp,norm_zero]
  obtain ⟨he,heLimit⟩ := product_jet_coefficients_tendsto μ ASDDomains.coefficientDimension
    c hc f hf B hB0 hfb hEnergyFin hEnergy
  have hσ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hLeibniz (n : ℕ) (p : P) (v : TangentSpace (𝓡 4) p) :
      CovariantSobolev.jetAt F g DA.val (Tn n) 1 p (fun _ => v) =
        χ n p • CovariantSobolev.jetAt F g DA.val T 1 p (fun _ => v) +
          mvfderiv (𝓡 4) (χ n) p v • T p 0 := by
    have hV := original_adjoint_scalar_first_native_jet_value E J g DA.val (Tn n) p v
    have hW := original_adjoint_scalar_first_native_jet_value E J g DA.val T p v
    have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
      ((hσ p).mdifferentiableAt (by simp)) ((hχ n).mdifferentiableAt (x := p) (by simp))
    exact hV.trans ((DFunLike.congr_fun hD v).trans
      (congrArg (fun z => χ n p • z + mvfderiv (𝓡 4) (χ n) p v • T p 0) hW.symm))
  have hRead0 (U : ASDAdjoint.CovariantTensor E 0)
      (hU : CovariantSobolev.SmoothTensor F U) (p : P) :
      Jv U 0 p = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) F g p b (U p) :=
    original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A.val.val DA 0 U hU 0 p
  have h0 (n : ℕ) : Jv (Tn n) 0 = fun p => χ n p • f p := by
    funext p
    let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) F g p b
    calc
      _ = R (χ n p • T p) := hRead0 (Tn n) (hTn n).1 p
      _ = χ n p • R (T p) := map_smul R _ _
      _ = _ := congrArg (fun x => χ n p • x) (hRead0 T hT p).symm
  have h1 (n : ℕ) : Jv (Tn n) 1 = fun p => χ n p • df p + e n p := by
    funext p
    apply WithLp.ofLp_injective 2
    funext k
    let i : Fin 4 := k.1 (0 : Fin 1)
    let v := CovariantSobolev.metricFrame g p i
    let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) F p b
    have hv : (fun j : Fin 1 => CovariantSobolev.metricFrame g p (k.1 j)) = fun _ => v := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
    have hW0 : f p (0,k.2) = R (T p 0) k.2 := by
      have hExact := congrArg (fun (x : J0) => x (0,k.2)) (hRead0 T hT p)
      refine hExact.trans ?_
      let q0 : Fin 0 → TangentSpace (𝓡 4) p := fun j =>
        CovariantSobolev.metricFrame g p ((0 : Fin 0 → Fin 4) j)
      change (R (T p q0)) k.2 = (R (T p 0)) k.2
      exact congrArg (fun x : Fin 0 → TangentSpace (𝓡 4) p => (R (T p x)) k.2)
        (Subsingleton.elim q0 0)
    have hRead (U : ASDAdjoint.CovariantTensor E 0) :
        (Jv U 1 p) k = (R (CovariantSobolev.jetAt F g DA.val U 1 p (fun _ => v))) k.2 := by
      change 1 * CovariantSobolev.metricFiberCoefficient F b p
        (CovariantSobolev.jetAt F g DA.val U 1 p
          (fun j => CovariantSobolev.metricFrame g p (k.1 j))) k.2 = _
      rw [one_mul]
      exact congrArg (fun x : Fin 1 → TangentSpace (𝓡 4) p =>
        (R (CovariantSobolev.jetAt F g DA.val U 1 p x)) k.2) hv
    have heVal : (e n p) k = c n p i * f p (0,k.2) := rfl
    change (Jv (Tn n) 1 p) k = (χ n p • df p + e n p) k
    rw [PiLp.add_apply,PiLp.smul_apply,heVal,hW0,hRead (Tn n)]
    have hdfRead := hRead T
    change df p k = _ at hdfRead
    rw [hdfRead]
    have hs := congrArg (fun x => (R x) k.2) (hLeibniz n p v)
    simpa only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,c,v,i] using hs
  obtain ⟨hfM,hfLim⟩ := scalar_cut_tends_in_original_L2 μ χ hχM hχB hφEv f hf
  obtain ⟨hdfM,hdfLim⟩ := scalar_cut_tends_in_original_L2 μ χ hχM hχB hφEv df hdf
  have hTMem (n : ℕ) (j : Fin 2) : MemLp (Jv (Tn n) j.val) 2 μ := by
    fin_cases j
    · exact (h0 n).symm ▸ hfM n
    · exact (h1 n).symm ▸ (hdfM n).add (he n)
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1
  let V (n : ℕ) : Core := ⟨⟨Tn n,(hTn n).1,hTMem n⟩,(hTn n).2⟩
  run_tac liftM (recordBoundary "ACTUAL_CORE_MEMLP_FIRST_JET_NATIVE_PRODUCT_PROVED")
  have hΔ0 (n : ℕ) :
      Jv (Tn n) 0 - Jv T 0 = fun p => (χ n p - 1) • f p := by
    rw [h0 n]
    funext p
    simp [f,sub_smul]
  have hΔ1 (n : ℕ) :
      Jv (Tn n) 1 - Jv T 1 = (fun p => (χ n p - 1) • df p) + e n := by
    rw [h1 n]
    funext p
    simp only [df,Pi.sub_apply,Pi.add_apply,sub_smul,one_smul]
    abel
  have hΔ1lim : Tendsto (fun n => eLpNorm (Jv (Tn n) 1 - Jv T 1) 2 μ) atTop (𝓝 0) := by
    have ha := hdfLim.add heLimit
    rw [add_zero] at ha
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => zero_le)
    intro n
    change eLpNorm (Jv (Tn n) 1 - Jv T 1) 2 μ ≤
      eLpNorm (fun p => (χ n p-1) • df p) 2 μ + eLpNorm (e n) 2 μ
    rw [hΔ1 n]
    exact eLpNorm_add_le (by norm_num)
  let proj (U : Core) (j : Fin 2) := (U.val.property.2 j).toLp (Jv U.val.val j.val)
  have hProj (j : Fin 2) : Tendsto (fun n => proj (V n) j) atTop (𝓝 (proj W j)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hdist (n : ℕ) :
        edist (proj (V n) j) (proj W j) = eLpNorm (Jv (Tn n) j.val - Jv T j.val) 2 μ :=
      Lp.edist_toLp_toLp _ _ _ _
    have hh : Tendsto (fun n => eLpNorm (Jv (Tn n) j.val - Jv T j.val) 2 μ) atTop (𝓝 0) := by
      fin_cases j
      · refine hfLim.congr' (Eventually.of_forall ?_)
        intro n
        exact congrArg (fun (h : P → J0) => eLpNorm h 2 μ) (hΔ0 n).symm
      · exact hΔ1lim
    exact hh.congr' (Eventually.of_forall fun n => (hdist n).symm)
  have hj : Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ A.val.val DA 0 1 (V n)) atTop
      (𝓝 (ASDDomains.jetMap E J S.atlas g μ A.val.val DA 0 1 W)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hProj)
  refine ⟨χ,V,?_,hφEv,hj⟩
  intro n
  refine ⟨hχ n,hχB n,rfl,?_,?_⟩
  · have hRange : Q n ⊆ range (Subtype.val : P → X) := by
      intro q hq
      exact ⟨⟨q,fun h => Set.disjoint_left.mp (hQAxis n) hq h⟩,rfl⟩
    have hComp : IsCompact ((Subtype.val : P → X) ⁻¹' Q n) :=
      (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hRange).mpr (hQCompact n)
    refine hComp.of_isClosed_subset isClosed_closure (closure_minimal ?_ ((hQCompact n).isClosed.preimage continuous_subtype_val))
    exact fun p hp => Classical.byContradiction fun h => hp (hTnZero n p h)
  · apply closure_minimal _ hKT.isClosed
    rintro x ⟨p,hp,rfl⟩
    by_contra hn
    exact hp (hTnZero n p (fun h => hn h.1))

run_cmd recordBoundary "ORIGINAL_EXACT_COMPACT_SCALAR_DELETED_AXIS_THEOREM_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
