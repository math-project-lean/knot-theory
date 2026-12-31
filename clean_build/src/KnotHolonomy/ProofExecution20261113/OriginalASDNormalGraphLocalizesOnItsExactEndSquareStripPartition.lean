import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphLocalizesOnItsExactEndSquareStripPartition

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1324:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1324_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_6da1bc9c82ac_B1324_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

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

private theorem smooth_deriv
 {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (deriv c) :=
  (contDiff_succ_iff_deriv.mp (by simpa using hc)).2.2

private theorem zero_off_tsupport {g : ℝ → ℝ} {s : Set ℝ} (hs : tsupport g ⊆ s) :
    ∀ t ∉ s, g t = 0 :=
  Function.support_subset_iff'.mp (subset_closure.trans hs)

private def IsMultiplier {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (M : Cylinder V →L[ℂ] Cylinder V) (c : ℝ → ℝ) : Prop :=
  ∀ f : Cylinder V, (fun t : ℝ => M f t) =ᵐ[volume] fun t => (c t : ℂ) • f t

private def modeCoordinate {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) : V →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap

private def modeTest {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (x : Cylinder V) (j : ℕ) (p : ℝ → ℝ) : ℂ :=
  ∫ t : ℝ, modeCoordinate b j (x t) * (p t : ℂ)

private def WeakTime {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (x y : Cylinder V) : Prop :=
  ∀ (j : ℕ) (p : ℝ → ℝ), ContDiff ℝ 1 p → HasCompactSupport p →
    modeTest b y j p = -modeTest b x j (deriv p)

private theorem modeTest_integrable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (x : Cylinder V) (j : ℕ) {p : ℝ → ℝ}
    (hp : Continuous p) (hpC : HasCompactSupport p) :
    Integrable (fun t : ℝ => modeCoordinate b j (x t) * (p t : ℂ)) volume := by
  have hpLp : MemLp (fun t : ℝ => (p t : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hp).memLp_of_hasCompactSupport
      (hpC.comp_left Complex.ofReal_zero)
  exact ((modeCoordinate b j).comp_memLp x).integrable_mul hpLp

private theorem c1_deriv_continuous {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    Continuous (deriv p) := by
  have h := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) p by simpa using hp)
  exact h.2.2.continuous

private theorem modeTest_add {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (x y : Cylinder V) (j : ℕ) {p : ℝ → ℝ}
    (hp : Continuous p) (hpC : HasCompactSupport p) :
    modeTest b (x + y) j p = modeTest b x j p + modeTest b y j p := by
  unfold modeTest
  rw [← integral_add (modeTest_integrable b x j hp hpC) (modeTest_integrable b y j hp hpC)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add x y] with t ht
  rw [ht, Pi.add_apply, map_add, add_mul]

private theorem weakTime_add {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {b : HilbertBasis ℕ ℂ V} {x₁ x₂ y₁ y₂ : Cylinder V}
    (h₁ : WeakTime b x₁ y₁) (h₂ : WeakTime b x₂ y₂) : WeakTime b (x₁ + x₂) (y₁ + y₂) := by
  intro j p hp hpC
  rw [modeTest_add b y₁ y₂ j hp.continuous hpC,
    modeTest_add b x₁ x₂ j (c1_deriv_continuous hp) hpC.deriv,
    h₁ j p hp hpC, h₂ j p hp hpC, neg_add]

private theorem weakTime_smooth_mul {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {b : HilbertBasis ℕ ℂ V} {x y xc yc : Cylinder V} {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hxy : WeakTime b x y)
    (hxc : (fun t : ℝ => xc t) =ᵐ[volume] fun t => (c t : ℂ) • x t)
    (hyc : (fun t : ℝ => yc t) =ᵐ[volume]
      fun t => (c t : ℂ) • y t + ((deriv c t : ℝ) : ℂ) • x t) :
    WeakTime b xc yc := by
  intro j p hp hpC
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by simp)
  let coord := modeCoordinate b j
  let a : ℝ → ℂ := fun t => coord (y t) * ((c * p) t : ℂ)
  let d : ℝ → ℂ := fun t => coord (x t) * ((deriv c * p) t : ℂ)
  let r : ℝ → ℂ := fun t => coord (x t) * ((c * deriv p) t : ℂ)
  have ha : Integrable a volume :=
    modeTest_integrable b y j (hc.continuous.mul hp.continuous) hpC.mul_left
  have hd : Integrable d volume :=
    modeTest_integrable b x j ((smooth_deriv hc).continuous.mul hp.continuous) hpC.mul_left
  have hr : Integrable r volume :=
    modeTest_integrable b x j (hc.continuous.mul (c1_deriv_continuous hp)) hpC.deriv.mul_left
  have htest :
      (∫ t : ℝ, a t) = -((∫ t : ℝ, d t) + (∫ t : ℝ, r t)) := by
    have h := hxy j (c * p) (hc1.mul hp) hpC.mul_left
    change (∫ t : ℝ, a t) = -(∫ t : ℝ, coord (x t) * ((deriv (c * p) t : ℝ) : ℂ)) at h
    rw [h, ← integral_add hd hr]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [deriv_mul (hc1.differentiable (by norm_num) t) (hp.differentiable (by norm_num) t)]
    simp only [d, r, Pi.mul_apply, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hleft : modeTest b yc j p = (∫ t : ℝ, a t) + (∫ t : ℝ, d t) := by
    rw [← integral_add ha hd]
    unfold modeTest
    apply integral_congr_ae
    filter_upwards [hyc] with t ht
    rw [ht]
    simp only [map_add, map_smul, smul_eq_mul, a, d, coord, Pi.mul_apply, Complex.ofReal_mul]
    ring
  have hright : modeTest b xc j (deriv p) = ∫ t : ℝ, r t := by
    unfold modeTest
    apply integral_congr_ae
    filter_upwards [hxc] with t ht
    rw [ht]
    simp only [map_smul, smul_eq_mul, r, coord, Pi.mul_apply, Complex.ofReal_mul]
    ring
  rw [hleft, hright, htest]
  ring

private theorem ae_mul_jet {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {c d : ℝ → ℝ} {M N : Cylinder V →L[ℂ] Cylinder V}
    (hM : IsMultiplier M c) (hN : IsMultiplier N d) (x y : Cylinder V) :
    (fun t : ℝ => (M y + N x) t) =ᵐ[volume] fun t =>
      (c t : ℂ) • y t + (d t : ℂ) • x t := by
  filter_upwards [Lp.coeFn_add (M y) (N x), hM y, hN x] with t h₀ h₁ h₂
  rw [h₀, Pi.add_apply, h₁, h₂]

private theorem weakTime_cutoff_two_jets {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {b : HilbertBasis ℕ ℂ V} {x xt xtt : Cylinder V} {c : ℝ → ℝ}
    {M0 M1 M2 : Cylinder V →L[ℂ] Cylinder V}
    (hc : ContDiff ℝ ∞ c) (h0 : IsMultiplier M0 c) (h1 : IsMultiplier M1 (deriv c))
    (h2 : IsMultiplier M2 (deriv (deriv c))) (hxt : WeakTime b x xt) (hxtt : WeakTime b xt xtt) :
    WeakTime b (M0 x) (M0 xt + M1 x) ∧
      WeakTime b (M0 xt + M1 x) ((M0 xtt + M1 xt) + (M1 xt + M2 x)) :=
  ⟨weakTime_smooth_mul hc hxt (h0 x) (ae_mul_jet h0 h1 x xt),
    weakTime_add (weakTime_smooth_mul hc hxtt (h0 xt) (ae_mul_jet h0 h1 xt xtt))
      (weakTime_smooth_mul (smooth_deriv hc) hxt (h1 x) (ae_mul_jet h1 h2 x xt))⟩


private def smallBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rOut := 1 / ((n : ℝ) + 1)
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private def smoothTest (g : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  MeasureTheory.convolution ((smallBump n).normed volume) g
    (ContinuousLinearMap.lsmul ℝ ℝ) volume

private theorem smoothTest_smooth {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    ContDiff ℝ ∞ (smoothTest g n) :=
  HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (smallBump n).hasCompactSupport_normed (smallBump n).contDiff_normed hg.locallyIntegrable

private theorem smoothTest_support {g : ℝ → ℝ} {R : ℝ}
    (hg : tsupport g ⊆ Metric.closedBall (0 : ℝ) R) (n : ℕ) :
    tsupport (smoothTest g n) ⊆ Metric.closedBall (0 : ℝ) (R + 1) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := (support_convolution_subset
    (f := (smallBump n).normed volume) (g := g) (ContinuousLinearMap.lsmul ℝ ℝ)) hx
  have ha' : ‖a‖ ≤ 1 := by
    rw [(smallBump n).support_normed_eq] at ha
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply div_le_one_of_le₀
      · linarith [Nat.cast_nonneg (α := ℝ) n]
      · positivity
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using ha : ‖a‖ < (smallBump n).rOut).le.trans hn
  have hb' : ‖b‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hg (subset_closure hb)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le a b).trans (by linarith)

private theorem modeTest_smooth_limit {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (x : Cylinder V) (j : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hgC : HasCompactSupport g) :
    Tendsto (fun n => modeTest b x j (smoothTest g n)) atTop (𝓝 (modeTest b x j g)) := by
  obtain ⟨R, hR⟩ := hgC.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM⟩ := hgC.exists_bound_of_continuousOn hg.continuousOn
  let C := max M 0
  have hBound (t : ℝ) : ‖g t‖ ≤ C := by
    by_cases ht : t ∈ tsupport g
    · exact (hM t ht).trans (le_max_left _ _)
    · rw [zero_off_tsupport Set.Subset.rfl t ht, norm_zero]
      exact le_max_right _ _
  have hConvBound (n : ℕ) (t : ℝ) : ‖smoothTest g n t‖ ≤ 3 * C := by
    have h := ContDiffBump.dist_normed_convolution_le (φ := smallBump n) (μ := volume)
      (x₀ := t) (ε := 2 * C) hg.aestronglyMeasurable (fun y _ => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hBound y, hBound t]))
    have hd : ‖smoothTest g n t - g t‖ ≤ 2 * C := by
      simpa only [smoothTest, dist_eq_norm] using h
    simpa only [sub_add_cancel] using (norm_add_le (smoothTest g n t - g t) (g t)).trans
      (show ‖smoothTest g n t - g t‖ + ‖g t‖ ≤ 3 * C by linarith [hBound t])
  let K := Metric.closedBall (0 : ℝ) (R + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let finiteBall : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let a := fun t : ℝ => modeCoordinate b j (x t)
  have ha : MemLp a 2 volume := (modeCoordinate b j).comp_memLp x
  have hInt : IntegrableOn a K volume := (ha.restrict K).integrable (by norm_num)
  have hIntBound : Integrable (K.indicator (fun t => ‖a t‖ * (3 * C))) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (hInt.norm.mul_const (3 * C))
  unfold modeTest
  refine tendsto_integral_of_dominated_convergence _ ?_ hIntBound ?_ ?_
  · intro n
    exact ha.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (smoothTest_smooth hg n).continuous).aestronglyMeasurable
  · intro n
    filter_upwards with t
    change ‖a t * (smoothTest g n t : ℂ)‖ ≤ K.indicator (fun t => ‖a t‖ * (3 * C)) t
    by_cases ht : t ∈ K
    · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hConvBound n t) (norm_nonneg _)
    · rw [Set.indicator_of_notMem ht, zero_off_tsupport (smoothTest_support hR n) t ht]
      simp
  · filter_upwards with t
    have hPt : Tendsto (fun n => smoothTest g n t) atTop (𝓝 (g t)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous (φ := smallBump) (μ := volume)
        tendsto_one_div_add_atTop_nhds_zero_nat hg t
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hPt)

private theorem weakTime_of_smooth {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {b : HilbertBasis ℕ ℂ V} {x y : Cylinder V}
    (h : ∀ (j : ℕ) (p : ℝ → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
      modeTest b y j p = -modeTest b x j (deriv p)) :
    WeakTime b x y := by
  intro j p hp hpC
  obtain ⟨R, hR⟩ := hpC.isBounded.subset_closedBall (0 : ℝ)
  have hderiv (n : ℕ) : deriv (smoothTest p n) = smoothTest (deriv p) n := by
    funext t
    exact (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (smallBump n).integrable_normed.locallyIntegrable hpC hp t).deriv
  have hApprox (n : ℕ) :
      modeTest b y j (smoothTest p n) = -modeTest b x j (smoothTest (deriv p) n) := by
    have hs : HasCompactSupport (smoothTest p n) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (smoothTest_support hR n)
    simpa only [hderiv n] using h j (smoothTest p n) (smoothTest_smooth hp.continuous n) hs
  apply tendsto_nhds_unique (modeTest_smooth_limit b y j hp.continuous hpC)
  exact ((modeTest_smooth_limit b x j (c1_deriv_continuous hp) hpC.deriv).neg).congr
    (fun n => (hApprox n).symm)

private theorem localize_graph {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (TB : V →ₗ.[ℂ] V) (ang : ℕ → ℝ)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((ang j : ℂ)^2) * b.repr x j)
    (T0 Tt Ttt Tww M0 M1 M2 : Cylinder V →L[ℂ] Cylinder V)
    (hJets : ∀ f : Cylinder V, WeakTime b (T0 f) (Tt f) ∧ WeakTime b (Tt f) (Ttt f) ∧
      (∀ᵐ t ∂volume, (T0 f t, Tww f t) ∈ TB.graph))
    (hRecover : ∀ u ut utt uww : Cylinder V,
      WeakTime b u ut → WeakTime b ut utt → (∀ᵐ t ∂volume, (u t, uww t) ∈ TB.graph) →
      let w := u - utt + uww
      T0 w = u ∧ Tt w = ut ∧ Ttt w = utt ∧ Tww w = uww)
    (hIdentity : ∀ f : Cylinder V, T0 f - Ttt f + Tww f = f)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (h0 : IsMultiplier M0 c) (h1 : IsMultiplier M1 (deriv c))
    (h2 : IsMultiplier M2 (deriv (deriv c))) :
    let G := M0 - (2 : ℂ) • M1.comp Tt - M2.comp T0
    T0.comp G = M0.comp T0 ∧
    Tt.comp G = M0.comp Tt + M1.comp T0 ∧
    Ttt.comp G = M0.comp Ttt + (2 : ℂ) • M1.comp Tt + M2.comp T0 ∧
    Tww.comp G = M0.comp Tww := by
  intro G
  have hAt (f : Cylinder V) :
      T0 (G f) = M0 (T0 f) ∧
      Tt (G f) = M0 (Tt f) + M1 (T0 f) ∧
      Ttt (G f) = M0 (Ttt f) + (2 : ℂ) • M1 (Tt f) + M2 (T0 f) ∧
      Tww (G f) = M0 (Tww f) := by
    obtain ⟨ht, htt, hAngular⟩ := hJets f
    obtain ⟨hxt, hxtt⟩ := weakTime_cutoff_two_jets hc h0 h1 h2 ht htt
    have hCutAngular : ∀ᵐ t ∂volume, (M0 (T0 f) t, M0 (Tww f) t) ∈ TB.graph := by
      filter_upwards [h0 (T0 f), h0 (Tww f), hAngular] with t hx hy hxy
      apply (hTB _ _).mpr
      intro j
      change modeCoordinate b j (M0 (Tww f) t) =
        ((ang j : ℂ) ^ 2) * modeCoordinate b j (M0 (T0 f) t)
      have hm : modeCoordinate b j (Tww f t) =
        ((ang j : ℂ) ^ 2) * modeCoordinate b j (T0 f t) := (hTB _ _).mp hxy j
      rw [hx, hy, map_smul, map_smul, hm]
      simp only [smul_eq_mul]
      ring
    have hGroup : (M0 (Ttt f) + M1 (Tt f)) + (M1 (Tt f) + M2 (T0 f)) =
        M0 (Ttt f) + (2 : ℂ) • M1 (Tt f) + M2 (T0 f) := by
      match_scalars <;> ring
    rw [hGroup] at hxtt
    have hInput : M0 (T0 f) - (M0 (Ttt f) + (2 : ℂ) • M1 (Tt f) + M2 (T0 f)) + M0 (Tww f) =
        G f := by
      have hmap := congrArg M0 (hIdentity f)
      rw [map_add, map_sub] at hmap
      simp only [G, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply]
      rw [← hmap]
      abel
    simpa only [hInput] using hRecover _ _ _ _ hxt hxtt hCutAngular
  exact ⟨ContinuousLinearMap.ext (fun f => (hAt f).1),
    ContinuousLinearMap.ext (fun f => (hAt f).2.1),
    ContinuousLinearMap.ext (fun f => (hAt f).2.2.1),
    ContinuousLinearMap.ext (fun f => (hAt f).2.2.2)⟩

private theorem drift_localization {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T0 Tt Ttt Tww M0 M1 M2 G N : Cylinder V →L[ℂ] Cylinder V)
    (d k : ℂ) (hN : N = Tww - Ttt - d • Tt - k • T0)
    (h0 : T0.comp G = M0.comp T0)
    (ht : Tt.comp G = M0.comp Tt + M1.comp T0)
    (htt : Ttt.comp G = M0.comp Ttt + (2 : ℂ) • M1.comp Tt + M2.comp T0)
    (hww : Tww.comp G = M0.comp Tww) :
    N.comp G = M0.comp N - (2 : ℂ) • M1.comp Tt - (M2 + d • M1).comp T0 := by
  ext1 f
  have h0f := DFunLike.congr_fun h0 f
  have htf := DFunLike.congr_fun ht f
  have httf := DFunLike.congr_fun htt f
  have hwwf := DFunLike.congr_fun hww f
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply] at h0f htf httf hwwf
  rw [hN]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, h0f, htf, httf, hwwf,
    map_sub, map_smul]
  match_scalars <;> ring

run_cmd recordBoundary "EXACT_LOCAL_GRAPH_MULTIPLIER"

private theorem norm_sq_integral {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : Cylinder V) : ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    ((‖f‖ ^ (2 : ℕ) : ℝ) : ℂ) = inner ℂ f f :=
      (Complex.ofReal_pow ‖f‖ 2).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
    _ = ∫ t : ℝ, inner ℂ (f t) (f t) := MeasureTheory.L2.inner_def f f
    _ = ∫ t : ℝ, ((‖f t‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact .of_forall fun t =>
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f t)).trans (Complex.ofReal_pow ‖f t‖ 2).symm
    _ = _ := integral_complex_ofReal

private theorem integrable_square {V : Type u} [NormedAddCommGroup V] (f : Cylinder V) :
    Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
  (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

private theorem local_input_energy {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A c d h : ℝ} (hc : |c| ≤ A) (hd : |d| ≤ A) (hh : |h| ≤ A)
    (x y z : V) :
    ‖(c : ℂ) • x - (2 : ℂ) • ((d : ℂ) • y) - (h : ℂ) • z‖ ^ 2 ≤
      (6 * A ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hNorm : ‖(c : ℂ) • x - (2 : ℂ) • ((d : ℂ) • y) - (h : ℂ) • z‖ ≤
      A * (‖x‖ + 2 * ‖y‖ + ‖z‖) := by
    calc
      _ ≤ ‖(c : ℂ) • x‖ + ‖(2 : ℂ) • ((d : ℂ) • y)‖ + ‖(h : ℂ) • z‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
        nlinarith [mul_le_mul_of_nonneg_right hc (norm_nonneg x),
          mul_le_mul_of_nonneg_right hd (norm_nonneg y),
          mul_le_mul_of_nonneg_right hh (norm_nonneg z)]
  have hSquares : (‖x‖ + 2 * ‖y‖ + ‖z‖) ^ 2 ≤
      6 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (2 * ‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖),
      sq_nonneg (‖y‖ - 2 * ‖z‖)]
  calc
    _ ≤ (A * (‖x‖ + 2 * ‖y‖ + ‖z‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = A ^ 2 * (‖x‖ + 2 * ‖y‖ + ‖z‖) ^ 2 := by ring
    _ ≤ _ := by
      rw [show 6 * A ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) =
        A ^ 2 * (6 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left hSquares (sq_nonneg A)

private theorem finite_strip_integral (slab : ℕ → Set ℝ)
    (hMeasure : Measure.sum (fun m => (volume : Measure ℝ).restrict (slab m)) ≤
      (2 : ℝ≥0∞) • (volume : Measure ℝ))
    (f : ℝ → ℝ) (hf : Integrable f volume) (hn : ∀ t, 0 ≤ f t) (I : Finset ℕ) :
    (∑ m ∈ I, ∫ t in slab m, f t) ≤ 2 * ∫ t, f t := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg hn))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg hn),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hf (.of_forall hn)]
  simp_rw [ofReal_integral_eq_lintegral_ofReal hf.integrableOn (.of_forall hn)]
  calc
    _ ≤ ∑' m, ∫⁻ t in slab m, ENNReal.ofReal (f t) := ENNReal.sum_le_tsum I
    _ ≤ _ := by
      rw [← lintegral_sum_measure]
      change _ ≤ (2 : ℝ≥0∞) • (∫⁻ t : ℝ, ENNReal.ofReal (f t))
      rw [← lintegral_smul_measure]
      exact lintegral_mono' hMeasure le_rfl

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_normal_graph_consumes_each_actual_cutoff_strip_with_summable_energy :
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
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
       let tr := Real.smoothTransition;
       let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
       let step := fun t : ℝ => tr (2 * (t - 3 / 2));
       let bStrip := fun (m : ℕ) (t : ℝ) => step (t - m) - step (t - (m + 1 : ℕ));
       let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val + 1) * bStrip m t;
       let slab := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
       ∃ C > (0 : ℝ),
         ∃ (M0 M1 M2 G : Fin 2 → ℕ → L →L[ℂ] L),
           (∀ p m f, (fun t : ℝ => M0 p m f t) =ᵐ[dt] fun t => (c p m t : ℂ) • f t) ∧
           (∀ p m f, (fun t : ℝ => M1 p m f t) =ᵐ[dt]
             fun t => ((deriv (c p m) t : ℝ) : ℂ) • f t) ∧
           (∀ p m f, (fun t : ℝ => M2 p m f t) =ᵐ[dt]
             fun t => ((deriv (deriv (c p m)) t : ℝ) : ℂ) • f t) ∧
           (∀ p m, G p m = M0 p m - (2 : ℂ) • (M1 p m).comp Tt - (M2 p m).comp T0) ∧
           (∀ p m,
             T0.comp (G p m) = (M0 p m).comp T0 ∧
             Tt.comp (G p m) = (M0 p m).comp Tt + (M1 p m).comp T0 ∧
             Ttt.comp (G p m) =
               (M0 p m).comp Ttt + (2 : ℂ) • (M1 p m).comp Tt + (M2 p m).comp T0 ∧
             Tww.comp (G p m) = (M0 p m).comp Tww ∧
             B.comp (G p m) = (M0 p m).comp B - (2 : ℂ) • (M1 p m).comp Tt -
               (M2 p m + ((2 * κ : ℝ) : ℂ) • M1 p m).comp T0 ∧
             Bo.comp (G p m) = (M0 p m).comp Bo - (2 : ℂ) • (M1 p m).comp Tt -
               (M2 p m - ((2 * κ : ℝ) : ℂ) • M1 p m).comp T0) ∧
           (∀ p m (f : L), ∀ᵐ t ∂dt, t ∉ slab m → G p m f t = 0) ∧
           (∀ p m (f : L),
             ‖G p m f‖ ^ 2 ≤ C ^ 2 *
               ∫ t in slab m, (‖f t‖ ^ 2 + ‖Tt f t‖ ^ 2 + ‖T0 f t‖ ^ 2) ∂dt) ∧
           ∀ p (f : L),
             Summable (fun m : ℕ => ‖G p m f‖ ^ 2) ∧
             (∑' m : ℕ, ‖G p m f‖ ^ 2) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  classical
  intro V vNorm vInner vComplete b freq e TB hTB hfreq hfinite dt L F q τ ang
    δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB κ Bo tr cut step bStrip c slab
  have sameMultiplier (X Y : L →L[ℂ] L) (m : ℝ × ℕ → ℂ)
      (hX : ∀ f : L, (fun a => F (X f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F f a)
      (hY : ∀ f : L, (fun a => F (Y f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F f a) : X = Y := by
    ext1 f
    apply F.injective
    exact Lp.ext ((hX f).trans (hY f).symm)
  obtain ⟨St,Stt,_,_,Sww,_,_,_,_,_,hSt,hStt,_,_,hSww,hAngular,hTime,hSymbol⟩ :=
    OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets.the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets
      V b freq e TB hTB hfreq T0 hT0
  have hStEq := sameMultiplier St Tt _ hSt hTt
  have hSttEq := sameMultiplier Stt Ttt _ hStt hTtt
  have hSwwEq := sameMultiplier Sww Tww _ hSww hTww
  subst St
  subst Stt
  subst Sww
  let d : ℂ := ((2 * κ : ℝ) : ℂ)
  let k : ℂ := ((κ ^ 2 : ℝ) : ℂ)
  have hBformula : B = Tww - Ttt - d • Tt - k • T0 := hSymbol δ B hB
  have hBoformula : Bo = Tww - Ttt - (-d) • Tt - k • T0 := by
    change Tww - Ttt + d • Tt - k • T0 = Tww - Ttt - (-d) • Tt - k • T0
    have hdneg : (-d) • Tt = -(d • Tt) := by
      match_scalars <;> ring
    rw [hdneg,sub_neg_eq_add]
  have hJets (f : L) : WeakTime b (T0 f) (Tt f) ∧ WeakTime b (Tt f) (Ttt f) ∧
      (∀ᵐ t ∂dt, (T0 f t, Tww f t) ∈ TB.graph) := by
    refine ⟨weakTime_of_smooth (fun j p hp hs => (hTime f j p hp hs).1),
      weakTime_of_smooth (fun j p hp hs => (hTime f j p hp hs).2.1), ?_⟩
    exact (hAngular f).mono fun _ ht => ht.1
  have hRecover (x xt xtt xww : L) (hx : WeakTime b x xt) (hxt : WeakTime b xt xtt)
      (hAngular : ∀ᵐ t ∂dt, (x t, xww t) ∈ TB.graph) :
      let w := x - xtt + xww
      T0 w = x ∧ Tt w = xt ∧ Ttt w = xtt ∧ Tww w = xww := by
    obtain ⟨_, h0, h1, h2, hw, _⟩ :=
      OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing.the_same_weak_time_and_angular_test_is_an_actual_whole_cylinder_graph_value
        V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB
        x xt xtt xww hx hxt hAngular
    exact ⟨h0, h1, h2, hw⟩
  have hIdentity (f : L) : T0 f - Ttt f + Tww f = f := by
    apply F.injective
    rw [map_add, map_sub]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (F (T0 f) - F (Ttt f)) (F (Tww f)),
      Lp.coeFn_sub (F (T0 f)) (F (Ttt f)), hT0 f, hTtt f,hTww f] with a hAdd hSub h0 htt hww
    rw [hAdd, Pi.add_apply, hSub, Pi.sub_apply, h0, htt, hww]
    have hqDef : (q a : ℂ) = 1 + (τ a : ℂ) ^ 2 + (ang a : ℂ) ^ 2 := by
      simp only [q, τ, ang, normalWeight, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one]
    have hqPos : 0 < q a := by
      dsimp [q, normalWeight]
      positivity
    have hq0 : (q a : ℂ) ≠ 0 := by exact_mod_cast hqPos.ne'
    calc
      _ = ((1 + (τ a : ℂ) ^ 2 + (ang a : ℂ) ^ 2) / (q a : ℂ)) * F f a := by ring
      _ = _ := by rw [← hqDef,div_self hq0,one_mul]
  have hStrip :=
    OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{u}
  obtain ⟨hCompact,_,_,_,hSmooth,_,_,⟨A,hA,hBound⟩,hMeasure,_⟩ := hStrip
  have hMul0 (p : Fin 2) (m : ℕ) :
      ∃ M : L →L[ℂ] L, IsMultiplier M (c p m) :=
    continuous_multiplier (c p m) (hSmooth p m).1.continuous A
      (fun t => (hBound p m t).1)
  have hMul1 (p : Fin 2) (m : ℕ) :
      ∃ M : L →L[ℂ] L, IsMultiplier M (deriv (c p m)) :=
    continuous_multiplier (deriv (c p m)) (smooth_deriv (hSmooth p m).1).continuous A
      (fun t => (hBound p m t).2.1)
  have hMul2 (p : Fin 2) (m : ℕ) :
      ∃ M : L →L[ℂ] L, IsMultiplier M (deriv (deriv (c p m))) :=
    continuous_multiplier (deriv (deriv (c p m))) (smooth_deriv (smooth_deriv (hSmooth p m).1)).continuous A
      (fun t => (hBound p m t).2.2)
  choose M0 h0 using hMul0
  choose M1 h1 using hMul1
  choose M2 h2 using hMul2
  let G (p : Fin 2) m := M0 p m - (2 : ℂ) • (M1 p m).comp Tt - (M2 p m).comp T0
  let K := 6 * A ^ 2
  let D := 1 + ‖Tt‖ ^ 2 + ‖T0‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := Real.sqrt (1 + K + 2 * K * D)
  have hCPos : 0 < 1 + K + 2 * K * D := by positivity
  have hC : 0 < C := Real.sqrt_pos_of_pos hCPos
  have hC2 : C ^ 2 = 1 + K + 2 * K * D := Real.sq_sqrt hCPos.le
  have hKC : K ≤ C ^ 2 := by rw [hC2]; nlinarith [mul_nonneg hK hD]
  have hDC : 2 * K * D ≤ C ^ 2 := by rw [hC2]; linarith
  have hGEq (p : Fin 2) (m : ℕ) (f : L) :
      (fun t : ℝ => G p m f t) =ᵐ[dt] fun t =>
        (c p m t : ℂ) • f t - (2 : ℂ) • ((deriv (c p m) t : ℝ) : ℂ) • Tt f t -
          ((deriv (deriv (c p m)) t : ℝ) : ℂ) • T0 f t := by
    let a := M0 p m f
    let b₁ := M1 p m (Tt f)
    let d₁ := M2 p m (T0 f)
    change (fun t : ℝ => (a - (2 : ℂ) • b₁ - d₁) t) =ᵐ[dt] _
    filter_upwards [Lp.coeFn_sub (a - (2 : ℂ) • b₁) d₁, Lp.coeFn_sub a ((2 : ℂ) • b₁),
      Lp.coeFn_smul (2 : ℂ) b₁, h0 p m f, h1 p m (Tt f),h2 p m (T0 f)] with t hs hs' hm ha hb hd
    rw [hs, Pi.sub_apply, hs',Pi.sub_apply,hm,Pi.smul_apply]
    change a t - (2 : ℂ) • b₁ t - d₁ t = _
    rw [show a t = _ from ha, show b₁ t = _ from hb, show d₁ t = _ from hd]
  have hOff (p : Fin 2) (m : ℕ) (f : L) : ∀ᵐ t ∂dt, t ∉ slab m → G p m f t = 0 := by
    filter_upwards [hGEq p m f] with t hEq ht
    have hsub := (hCompact m).2.1
    have hz0 : c p m t = 0 := zero_off_tsupport ((hSmooth p m).2.1.trans hsub) t ht
    have hz1 : deriv (c p m) t = 0 := zero_off_tsupport ((hSmooth p m).2.2.1.trans hsub) t ht
    have hz2 : deriv (deriv (c p m)) t = 0 := zero_off_tsupport ((hSmooth p m).2.2.2.trans hsub) t ht
    rw [hEq, hz0, hz1, hz2]
    simp
  let energy (f : L) (t : ℝ) := ‖f t‖ ^ 2 + ‖Tt f t‖ ^ 2 + ‖T0 f t‖ ^ 2
  have hEnn (f : L) (t : ℝ) : 0 ≤ energy f t := by dsimp [energy]; positivity
  have hEnI (f : L) : Integrable (energy f) dt :=
    ((integrable_square f).add (integrable_square (Tt f))).add (integrable_square (T0 f))
  have hSlab (p : Fin 2) (m : ℕ) (f : L) : ‖G p m f‖ ^ 2 ≤ K * ∫ t in slab m, energy f t ∂dt := by
    rw [norm_sq_integral]
    have hexact : (∫ t : ℝ, ‖G p m f t‖ ^ 2 ∂dt) = ∫ t in slab m, ‖G p m f t‖ ^ 2 ∂dt := by
      rw [← integral_indicator (show MeasurableSet (slab m) from isOpen_Ioo.measurableSet)]
      apply integral_congr_ae
      filter_upwards [hOff p m f] with t ht
      by_cases hs : t ∈ slab m
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, ht hs, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hexact, ← integral_const_mul]
    refine integral_mono_ae (integrable_square (G p m f)).integrableOn
      ((hEnI f).integrableOn.const_mul K) ?_
    filter_upwards [(hGEq p m f).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
    rw [ht]
    exact local_input_energy (hBound p m t).1 (hBound p m t).2.1 (hBound p m t).2.2
      (f t) (Tt f t) (T0 f t)
  refine ⟨C,hC,M0,M1,M2,G,h0,h1,h2,fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro p m
    obtain ⟨h0G,htG,httG,hwwG⟩ := localize_graph b TB (freq e) hTB
      T0 Tt Ttt Tww (M0 p m) (M1 p m) (M2 p m)
      hJets hRecover hIdentity (c p m) (hSmooth p m).1 (h0 p m) (h1 p m) (h2 p m)
    have hp := drift_localization T0 Tt Ttt Tww (M0 p m) (M1 p m) (M2 p m) (G p m) B
      d k hBformula h0G htG httG hwwG
    have hm := drift_localization T0 Tt Ttt Tww (M0 p m) (M1 p m) (M2 p m) (G p m) Bo
      (-d) k hBoformula h0G htG httG hwwG
    refine ⟨h0G,htG,httG,hwwG,hp,?_⟩
    have hdneg : (-d) • M1 p m = -(d • M1 p m) := by
      match_scalars <;> ring
    rw [hdneg, ← sub_eq_add_neg] at hm
    exact hm
  · exact hOff
  · intro p m f
    exact (hSlab p m f).trans
      (mul_le_mul_of_nonneg_right hKC (integral_nonneg (hEnn f)))
  run_tac liftM (recordBoundary "EXACT_SAME_STRIPS_AND_ENERGIES")
  intro p f
  have hTotal : (∫ t : ℝ, energy f t ∂dt) ≤ D * ‖f‖ ^ 2 := by
    have hAdd : (∫ t : ℝ, energy f t ∂dt) = ‖f‖ ^ 2 + ‖Tt f‖ ^ 2 + ‖T0 f‖ ^ 2 := by
      calc
        _ = (∫ t : ℝ, ‖f t‖ ^ 2 + ‖Tt f t‖ ^ 2 ∂dt) + ∫ t : ℝ, ‖T0 f t‖ ^ 2 ∂dt :=
          integral_add ((integrable_square f).add (integrable_square (Tt f))) (integrable_square (T0 f))
        _ = _ := by
          rw [integral_add (integrable_square f) (integrable_square (Tt f)),
            ← norm_sq_integral, ← norm_sq_integral, ← norm_sq_integral]
    rw [hAdd]
    have ht := pow_le_pow_left₀ (norm_nonneg (Tt f)) (Tt.le_opNorm f) 2
    have hz := pow_le_pow_left₀ (norm_nonneg (T0 f)) (T0.le_opNorm f) 2
    rw [mul_pow] at ht hz
    dsimp [D]
    nlinarith
  have hFinite (I : Finset ℕ) : (∑ m ∈ I, ‖G p m f‖ ^ 2) ≤ C ^ 2 * ‖f‖ ^ 2 := calc
    _ ≤ ∑ m ∈ I, K * ∫ t in slab m, energy f t ∂dt := Finset.sum_le_sum fun m _ => hSlab p m f
    _ = K * ∑ m ∈ I, ∫ t in slab m, energy f t ∂dt := (Finset.mul_sum ..).symm
    _ ≤ K * (2 * ∫ t : ℝ, energy f t ∂dt) :=
      mul_le_mul_of_nonneg_left (finite_strip_integral slab hMeasure (energy f) (hEnI f) (hEnn f) I) hK
    _ ≤ (2 * K * D) * ‖f‖ ^ 2 := by
      rw [show (2 * K * D) * ‖f‖ ^ 2 = K * (2 * (D * ‖f‖ ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTotal (by norm_num)) hK
    _ ≤ _ := mul_le_mul_of_nonneg_right hDC (sq_nonneg _)
  have hSum : Summable (fun m : ℕ => ‖G p m f‖ ^ 2) :=
    summable_of_sum_le (fun m => sq_nonneg _) hFinite
  exact ⟨hSum,hSum.tsum_le_of_sum_le hFinite⟩

run_cmd recordBoundary "SAME_EXACT_STRIP_GRAPHS_AND_SQUARE_ENERGY"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphLocalizesOnItsExactEndSquareStripPartition
