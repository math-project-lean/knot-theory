import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndPatchHasBothExactCompactOverlapDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndPatchHasItsExactCompactLeftGraphDefects
universe u v


private abbrev Cylinder (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 volume

private def phase (t : ℝ) : ℝ := (Real.pi / 2) * Real.smoothTransition (t - 2)

private theorem phase_smooth : ContDiff ℝ ∞ phase :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem deriv_supported_between {c : ℝ → ℝ} {l r left right : ℝ}
    (hl : ∀ t < l, c t = left) (hr : ∀ t > r, c t = right) :
    tsupport (deriv c) ⊆ Icc l r := by
  apply closure_minimal _ isClosed_Icc
  apply Function.support_subset_iff'.mpr
  intro t ht
  by_cases h : t < l
  · have heq : c =ᶠ[𝓝 t] fun _ => left := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact hl x hx
    simpa using heq.deriv_eq
  · have h' : r < t := by
      by_contra! hn
      exact ht ⟨le_of_not_gt h, hn⟩
    have heq : c =ᶠ[𝓝 t] fun _ => right := by
      filter_upwards [Ioi_mem_nhds h'] with x hx
      exact hr x hx
    simpa using heq.deriv_eq

private theorem transition_deriv_support (g : ℝ → ℝ) :
    tsupport (deriv (g ∘ phase)) ⊆ Icc 2 3 := by
  apply deriv_supported_between (left := g 0) (right := g (Real.pi / 2))
  · intro t ht
    simp [phase, Real.smoothTransition.zero_of_nonpos (by linarith : t - 2 ≤ 0)]
  · intro t ht
    simp [phase, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 2)]

private theorem smooth_deriv {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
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


private def cutoffDefect {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M1 M2 : Cylinder V →L[ℂ] Cylinder V) (d : ℂ)
    (Y X0 : X →L[ℂ] Cylinder V) : X →L[ℂ] Cylinder V :=
  ((-2 : ℂ) • M1).comp Y - (M2 + d • M1).comp X0

private def cutoffInput {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T0 Tt Ttt Tww M0 M1 M2 : Cylinder V →L[ℂ] Cylinder V)
    (G : X →L[ℂ] Cylinder V) : X →L[ℂ] Cylinder V :=
  (M0.comp (T0.comp G) -
    ((M0.comp (Ttt.comp G) + M1.comp (Tt.comp G)) +
      (M1.comp (Tt.comp G) + M2.comp (T0.comp G)))) + M0.comp (Tww.comp G)

private theorem cutoff_input_graph {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : HilbertBasis ℕ ℂ V) (TB : V →ₗ.[ℂ] V) (ang : ℕ → ℝ)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((ang j : ℂ)^2) * b.repr x j)
    (T0 Tt Ttt Tww N M0 M1 M2 : Cylinder V →L[ℂ] Cylinder V)
    (d k : ℂ) (hN : N = Tww - Ttt - d • Tt - k • T0)
    (hJets : ∀ f : Cylinder V, WeakTime b (T0 f) (Tt f) ∧ WeakTime b (Tt f) (Ttt f) ∧
      (∀ᵐ t ∂volume, (T0 f t, Tww f t) ∈ TB.graph))
    (hRecover : ∀ u ut utt uww : Cylinder V,
      WeakTime b u ut → WeakTime b ut utt → (∀ᵐ t ∂volume, (u t, uww t) ∈ TB.graph) →
      let w := u - utt + uww
      T0 w = u ∧ Tt w = ut ∧ Ttt w = utt ∧ Tww w = uww)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (h0 : IsMultiplier M0 c) (h1 : IsMultiplier M1 (deriv c))
    (h2 : IsMultiplier M2 (deriv (deriv c))) (G : X →L[ℂ] Cylinder V) :
    let W := cutoffInput T0 Tt Ttt Tww M0 M1 M2 G
    T0.comp W = M0.comp (T0.comp G) ∧
      Tt.comp W = M0.comp (Tt.comp G) + M1.comp (T0.comp G) ∧
      N.comp W = M0.comp (N.comp G) + cutoffDefect M1 M2 d (Tt.comp G) (T0.comp G) := by
  intro W
  have hAt (f : X) :
      T0 (W f) = M0 (T0 (G f)) ∧
      Tt (W f) = M0 (Tt (G f)) + M1 (T0 (G f)) ∧
      Ttt (W f) = (M0 (Ttt (G f)) + M1 (Tt (G f))) + (M1 (Tt (G f)) + M2 (T0 (G f))) ∧
      Tww (W f) = M0 (Tww (G f)) := by
    let g := G f
    obtain ⟨ht, htt, hAngular⟩ := hJets g
    obtain ⟨hxt, hxtt⟩ := weakTime_cutoff_two_jets hc h0 h1 h2 ht htt
    have hCutAngular : ∀ᵐ t ∂volume, (M0 (T0 g) t, M0 (Tww g) t) ∈ TB.graph := by
      filter_upwards [h0 (T0 g), h0 (Tww g), hAngular] with t hx hy hxy
      apply (hTB _ _).mpr
      intro j
      change modeCoordinate b j (M0 (Tww g) t) = ((ang j : ℂ) ^ 2) * modeCoordinate b j (M0 (T0 g) t)
      have hm : modeCoordinate b j (Tww g t) = ((ang j : ℂ) ^ 2) * modeCoordinate b j (T0 g t) :=
        (hTB _ _).mp hxy j
      rw [hx, hy, map_smul, map_smul, hm]
      simp only [smul_eq_mul]
      ring
    exact hRecover _ _ _ _ hxt hxtt hCutAngular
  refine ⟨ContinuousLinearMap.ext (fun f => (hAt f).1),
    ContinuousLinearMap.ext (fun f => (hAt f).2.1), ?_⟩
  ext1 f
  obtain ⟨hw0, hwt, hwtt, hwww⟩ := hAt f
  change N (W f) = M0 (N (G f)) + cutoffDefect M1 M2 d (Tt.comp G) (T0.comp G) f
  rw [hN]
  simp only [cutoffDefect, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, smul_apply, hw0, hwt, hwtt, hwww,
    map_sub, map_smul]
  match_scalars <;> ring


theorem the_same_physical_end_patch_has_both_exact_left_graph_defects : ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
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
      let ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 + t) * Real.smoothTransition (2 - t);
      let χ := fun (n : ℕ) (t : ℝ) => ψ (t / ((n : ℝ) + 1));
      ∀ γ : ℝ, 0 < δ → δ < γ →
        (∀ j : ℕ, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
        let σp := normalSymbol δ freq e;
        let σm := normalSymbol (-δ) freq e;
        ∃ C > (0 : ℝ), (∀ a, q a ≤ C * ‖σp a‖ ∧ q a ≤ C * ‖σm a‖) ∧
        ∃ (Ip Im : L →L[ℂ] L),
          Ip.comp B = ContinuousLinearMap.id ℂ L ∧ B.comp Ip = ContinuousLinearMap.id ℂ L ∧
          Im.comp Bo = ContinuousLinearMap.id ℂ L ∧ Bo.comp Im = ContinuousLinearMap.id ℂ L ∧
          Ip.adjoint = Im ∧ ‖Ip‖ ≤ C ∧ ‖Im‖ ≤ C ∧
          (∀ f : L, (fun a => F (Ip f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((q a : ℂ) / σp a) * F f a) ∧
          (∀ f : L, (fun a => F (Im f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((q a : ℂ) / σm a) * F f a) ∧
          let Rp := T0.comp Ip;
          let Rm := T0.comp Im;
          (∀ f : L, (fun a => F (Rp f) a) =ᵐ[ScalarModeMeasure]
            fun a => (σp a)⁻¹ * F f a) ∧
          (∀ f : L, (fun a => F (Rm f) a) =ᵐ[ScalarModeMeasure]
            fun a => (σm a)⁻¹ * F f a) ∧
          Rp.adjoint = Rm ∧ ‖Rp‖ ≤ C * ‖T0‖ ∧ ‖Rm‖ ≤ C * ‖T0‖ ∧
          ∃ M : ℕ → L →L[ℂ] L,
            (∀ n f, (fun t : ℝ => M n f t) =ᵐ[dt] fun t => (χ n t : ℂ) • f t) ∧
            (∀ n, (M n).adjoint = M n ∧ ‖M n‖ ≤ 1 ∧ IsCompactOperator ((M n).comp T0)) ∧
            let Cp := fun n => (M n).comp (Rp.comp (M n));
            let Cm := fun n => (M n).comp (Rm.comp (M n));
            (∀ n, (Cp n).adjoint = Cm n ∧ IsCompactOperator (Cp n) ∧ IsCompactOperator (Cm n)) ∧
            (∀ f : L,
              Tendsto (fun n => Cp n f) atTop (𝓝 (Rp f)) ∧
              Tendsto (fun n => Cm n f) atTop (𝓝 (Rm f))) ∧
            let timeSet : Set ℝ := Set.Ioi 1;
            let dtTail := dt.restrict timeSet;
            let Tail := Lp (α := ℝ) V 2 dtTail;
            let far := fun t : ℝ =>
              Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
            ∀ (zeroExtend : Tail →ₗᵢ[ℂ] L),
              (∀ g : Tail, (fun t : ℝ => zeroExtend g t) =ᵐ[dt]
                timeSet.indicator (fun t => g t)) →
              let J := zeroExtend.toContinuousLinearMap;
              ∃ (readTail : L →L[ℂ] Tail) (Fout : L →L[ℂ] L),
                readTail = J.adjoint ∧ readTail.comp J = ContinuousLinearMap.id ℂ Tail ∧
                (∀ f : L, (fun t : ℝ => readTail f t) =ᵐ[dtTail] fun t => f t) ∧
                (∀ f : L, (fun t : ℝ => J (readTail f) t) =ᵐ[dt]
                  timeSet.indicator (fun t => f t)) ∧
                ‖J‖ ≤ 1 ∧ ‖readTail‖ ≤ 1 ∧
                Fout.adjoint = Fout ∧ ‖Fout‖ ≤ 1 ∧
                (∀ f : L, (fun t : ℝ => Fout f t) =ᵐ[dt] fun t => (far t : ℂ) • f t) ∧
                J.comp (readTail.comp Fout) = Fout ∧
                let transfer := fun (R : L →L[ℂ] L) => readTail.comp (Fout.comp (R.comp (Fout.comp J)));
                let Pp := transfer Rp;
                let Pm := transfer Rm;
                let Ppn := fun n => transfer (Cp n);
                let Pmn := fun n => transfer (Cm n);
                Pp.adjoint = Pm ∧ ‖Pp‖ ≤ C * ‖T0‖ ∧ ‖Pm‖ ≤ C * ‖T0‖ ∧
                (∀ n, (Ppn n).adjoint = Pmn n ∧ IsCompactOperator (Ppn n) ∧ IsCompactOperator (Pmn n)) ∧
                (∀ f : Tail, Tendsto (fun n => Ppn n f) atTop (𝓝 (Pp f)) ∧
                  Tendsto (fun n => Pmn n f) atTop (𝓝 (Pm f))) ∧
                letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
                ∀ (A : Type v) [NormedAddCommGroup A] [NormedSpace ℝ A]
                  (U : A ≃ₗᵢ[ℝ] Tail),
                  ∃ (Gp Gm : A →L[ℝ] A) (Gpn Gmn : ℕ → A →L[ℝ] A),
                    (∀ a : A, U (Gp a) = Pp (U a) ∧ U (Gm a) = Pm (U a)) ∧
                    (∀ n (a : A), U (Gpn n a) = Ppn n (U a) ∧
                      U (Gmn n a) = Pmn n (U a)) ∧
                    ‖Gp‖ ≤ C * ‖T0‖ ∧ ‖Gm‖ ≤ C * ‖T0‖ ∧
                    (∀ a b : A, inner ℂ (U (Gp a)) (U b) = inner ℂ (U a) (U (Gm b))) ∧
                    (∀ n, IsCompactOperator (Gpn n) ∧ IsCompactOperator (Gmn n) ∧
                      ∀ a b : A, inner ℂ (U (Gpn n a)) (U b) = inner ℂ (U a) (U (Gmn n b))) ∧
                    (∀ a : A, Tendsto (fun n => Gpn n a) atTop (𝓝 (Gp a)) ∧
                      Tendsto (fun n => Gmn n a) atTop (𝓝 (Gm a))) ∧
                    let body : ℝ → ℝ := fun t => Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2));
                    let ρ : ℝ → ℝ := fun t =>
                      Real.smoothTransition (2 * (t - 5/4)) * Real.smoothTransition (9/2 - t);
                    let Rhs := Fout.comp J;
                    ∃ (F1 F2 Z0 Z1 Z2 : L →L[ℂ] L),
                      (∀ f : L, (fun t : ℝ => F1 f t) =ᵐ[dt] fun t => ((deriv far t : ℝ) : ℂ) • f t) ∧
                      (∀ f : L, (fun t : ℝ => F2 f t) =ᵐ[dt] fun t => ((deriv (deriv far) t : ℝ) : ℂ) • f t) ∧
                      (∀ f : L, (fun t : ℝ => Z0 f t) =ᵐ[dt] fun t => (body t : ℂ) • f t) ∧
                      (∀ f : L, (fun t : ℝ => Z1 f t) =ᵐ[dt] fun t => ((deriv body t : ℝ) : ℂ) • f t) ∧
                      (∀ f : L, (fun t : ℝ => Z2 f t) =ᵐ[dt] fun t => ((deriv (deriv body) t : ℝ) : ℂ) • f t) ∧
                      ∃ (Vp Vm Dp Dm : Tail →L[ℂ] Tail),
                        IsCompactOperator Vp ∧ IsCompactOperator Vm ∧ IsCompactOperator Dp ∧ IsCompactOperator Dm ∧
                        (∀ f : Tail, (fun t : ℝ => J (Vp f) t) =ᵐ[dt] fun t => (ρ t : ℂ) • J (Pp f) t) ∧
                        (∀ f : Tail, (fun t : ℝ => J (Vm f) t) =ᵐ[dt] fun t => (ρ t : ℂ) • J (Pm f) t) ∧
                        (∀ f : Tail, (fun t : ℝ => J (Dp f) t) =ᵐ[dt]
                          fun t => ((ρ t * far t : ℝ) : ℂ) • Tt (Ip (Rhs f)) t +
                            ((deriv (fun r : ℝ => ρ r * far r) t : ℝ) : ℂ) • Rp (Rhs f) t) ∧
                        (∀ f : Tail, (fun t : ℝ => J (Dm f) t) =ᵐ[dt]
                          fun t => ((ρ t * far t : ℝ) : ℂ) • Tt (Im (Rhs f)) t +
                            ((deriv (fun r : ℝ => ρ r * far r) t : ℝ) : ℂ) • Rm (Rhs f) t) ∧
                        let Eplus := readTail.comp
                          ((((-2 : ℂ) • F1).comp (Tt.comp Ip) -
                            (F2 + ((2 * κ : ℝ) : ℂ) • F1).comp Rp).comp Rhs);
                        let Eminus := readTail.comp
                          ((((-2 : ℂ) • F1).comp (Tt.comp Im) -
                            (F2 - ((2 * κ : ℝ) : ℂ) • F1).comp Rm).comp Rhs);
                        let Hplus := readTail.comp
                          (((-2 : ℂ) • Z1).comp (J.comp Dp) -
                            (Z2 + ((2 * κ : ℝ) : ℂ) • Z1).comp (J.comp Vp));
                        let Hminus := readTail.comp
                          (((-2 : ℂ) • Z1).comp (J.comp Dm) -
                            (Z2 - ((2 * κ : ℝ) : ℂ) • Z1).comp (J.comp Vm));
                        let C0 := readTail.comp (Fout.comp Rhs);
                        let Z := readTail.comp (Z0.comp J);
                        IsCompactOperator Eplus ∧ IsCompactOperator Eminus ∧
                        IsCompactOperator Hplus ∧ IsCompactOperator Hminus ∧
                        (∀ f : Tail, (fun t : ℝ => C0 f t) =ᵐ[dtTail] fun t => ((far t ^ 2 : ℝ) : ℂ) • f t) ∧
                        (∀ f : Tail, (fun t : ℝ => Z f t) =ᵐ[dtTail] fun t => (body t : ℂ) • f t) ∧
                        ∃ (Wp Wm Wbp Wbm : Tail →L[ℂ] L),
                          T0.comp Wp = J.comp Pp ∧ T0.comp Wm = J.comp Pm ∧
                          B.comp Wp = J.comp (C0 + Eplus) ∧ Bo.comp Wm = J.comp (C0 + Eminus) ∧
                          T0.comp Wbp = J.comp (Z.comp Pp) ∧ T0.comp Wbm = J.comp (Z.comp Pm) ∧
                          B.comp Wbp = J.comp (Z.comp (C0 + Eplus) + Hplus) ∧
                          Bo.comp Wbm = J.comp (Z.comp (C0 + Eminus) + Hminus) ∧
                          ∃ (Ep Em Hp Hm : A →L[ℝ] A),
                            IsCompactOperator Ep ∧ IsCompactOperator Em ∧
                            IsCompactOperator Hp ∧ IsCompactOperator Hm ∧
                            (∀ a : A, U (Ep a) = Eplus (U a) ∧ U (Em a) = Eminus (U a) ∧
                              U (Hp a) = Hplus (U a) ∧ U (Hm a) = Hminus (U a)) ∧
                            let Kfp := ((-2 : ℂ) • F1).comp Tt -
                              (F2 + ((2 * κ : ℝ) : ℂ) • F1).comp T0;
                            let Kfm := ((-2 : ℂ) • F1).comp Tt -
                              (F2 - ((2 * κ : ℝ) : ℂ) • F1).comp T0;
                            let Kbp := ((-2 : ℂ) • Z1).comp Tt -
                              (Z2 + ((2 * κ : ℝ) : ℂ) • Z1).comp T0;
                            let Kbm := ((-2 : ℂ) • Z1).comp Tt -
                              (Z2 - ((2 * κ : ℝ) : ℂ) • Z1).comp T0;
                            IsCompactOperator Kfp ∧ IsCompactOperator Kfm ∧
                            IsCompactOperator Kbp ∧ IsCompactOperator Kbm ∧
                            ∃ (Gfar Gbody : L →L[ℂ] L),
                              T0.comp Gfar = Fout.comp T0 ∧ T0.comp Gbody = Z0.comp T0 ∧
                              B.comp Gfar = Fout.comp B + Kfp ∧
                              Bo.comp Gfar = Fout.comp Bo + Kfm ∧
                              B.comp Gbody = Z0.comp B + Kbp ∧
                              Bo.comp Gbody = Z0.comp Bo + Kbm ∧
                              let Gsq := Gfar.comp Gfar;
                              let Gover := Gbody.comp Gsq;
                              (∀ f : L, (fun t : ℝ => T0 (Gsq f) t) =ᵐ[dt]
                                fun t => ((far t ^ 2 : ℝ) : ℂ) • T0 f t) ∧
                              (∀ f : L, (fun t : ℝ => T0 (Gover f) t) =ᵐ[dt]
                                fun t => ((body t * far t ^ 2 : ℝ) : ℂ) • T0 f t) ∧
                              Wbp = Gbody.comp Wp ∧ Wbm = Gbody.comp Wm ∧
                              let LpDef := Gfar.comp (Ip.comp Kfp);
                              let LmDef := Gfar.comp (Im.comp Kfm);
                              let LbpDef := Gbody.comp LpDef;
                              let LbmDef := Gbody.comp LmDef;
                              Gsq - Wp.comp (readTail.comp B) = LpDef ∧
                              Gsq - Wm.comp (readTail.comp Bo) = LmDef ∧
                              Gover - Wbp.comp (readTail.comp B) = LbpDef ∧
                              Gover - Wbm.comp (readTail.comp Bo) = LbmDef ∧
                              IsCompactOperator LpDef ∧ IsCompactOperator LmDef ∧
                              IsCompactOperator LbpDef ∧ IsCompactOperator LbmDef := by
  intro V _ _ _ b freq e TB hTB hfreq hfinite dt L F q tau ang
    δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB kappa Bo psi chiN gamma hd hdg hgap sp sm
  have sameMultiplier (X Y : L →L[ℂ] L) (m : ℝ × ℕ → ℂ)
      (hX : ∀ f : L, (fun a => F (X f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F f a)
      (hY : ∀ f : L, (fun a => F (Y f) a) =ᵐ[ScalarModeMeasure] fun a => m a * F f a) : X = Y := by
    ext1 f
    apply F.injective
    exact Lp.ext ((hX f).trans (hY f).symm)
  obtain ⟨S0, S1, _, _, hS0, hS1, _, hCompact⟩ :=
    OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets.the_same_modal_normal_domain_has_compact_localized_order_zero_and_one_time_jets
      V b freq e hfinite
  have hS0eq : S0 = T0 := sameMultiplier S0 T0 _ hS0 hT0
  have hS1eq : S1 = Tt := sameMultiplier S1 Tt _ hS1 hTt
  subst S0
  subst S1
  obtain ⟨St, Stt, _, _, Sww, _, _, _, _, _, hSt, hStt, _, _, hSww, hAngular, hTime, hSymbol⟩ :=
    OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets.the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets
      V b freq e TB hTB hfreq T0 hT0
  have hSteq : St = Tt := sameMultiplier St Tt _ hSt hTt
  have hStteq : Stt = Ttt := sameMultiplier Stt Ttt _ hStt hTtt
  have hSwweq : Sww = Tww := sameMultiplier Sww Tww _ hSww hTww
  subst St
  subst Stt
  subst Sww
  have hBformula : B = Tww - Ttt - ((2 * kappa : ℝ) : ℂ) • Tt - ((kappa ^ 2 : ℝ) : ℂ) • T0 :=
    hSymbol δ B hB
  have hBoformula : Bo = Tww - Ttt - (-((2 * kappa : ℝ) : ℂ)) • Tt -
      ((kappa ^ 2 : ℝ) : ℂ) • T0 := by
    dsimp only [Bo]
    match_scalars <;> ring

  have hJets (f : L) : WeakTime b (T0 f) (Tt f) ∧ WeakTime b (Tt f) (Ttt f) ∧
      (∀ᵐ t ∂dt, (T0 f t, Tww f t) ∈ TB.graph) := by
    refine ⟨weakTime_of_smooth (fun j p hp hs => (hTime f j p hp hs).1),
      weakTime_of_smooth (fun j p hp hs => (hTime f j p hp hs).2.1), ?_⟩
    filter_upwards [hAngular f] with t ht
    exact ht.1
  have hRecover (x xt xtt xww : L) (hx : WeakTime b x xt) (hxt : WeakTime b xt xtt)
      (hAngular : ∀ᵐ t ∂dt, (x t, xww t) ∈ TB.graph) :
      let w := x - xtt + xww
      T0 w = x ∧ Tt w = xt ∧ Ttt w = xtt ∧ Tww w = xww := by
    obtain ⟨_, h0, h1, h2, hw, _⟩ :=
      OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing.the_same_weak_time_and_angular_test_is_an_actual_whole_cylinder_graph_value
        V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB
        x xt xtt xww hx hxt hAngular
    exact ⟨h0, h1, h2, hw⟩

  obtain ⟨C, hC, hsig, Ip, Im, hIpB, hBIp, hImBo, hBoIm,
      hIadj, hIpNorm, hImNorm, hIpFourier, hImFourier, hAfterI⟩ :=
    OriginalASDPhysicalEndPatchHasBothExactCompactOverlapDefects.the_same_physical_end_patch_has_both_exact_normal_and_body_overlap_defects
      V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB gamma hd hdg hgap
  refine ⟨C, hC, hsig, Ip, Im, hIpB, hBIp, hImBo, hBoIm, hIadj, hIpNorm, hImNorm,
    hIpFourier, hImFourier, ?_⟩
  intro Rp Rm
  obtain ⟨hRpFourier, hRmFourier, hRadj, hRpNorm, hRmNorm, M, hM, hMNorm, hAfterM⟩ := hAfterI
  refine ⟨hRpFourier, hRmFourier, hRadj, hRpNorm, hRmNorm, M, hM, hMNorm, ?_⟩
  intro Cp Cm
  obtain ⟨hCpair, hClimit, hTail⟩ := hAfterM
  refine ⟨hCpair, hClimit, ?_⟩
  intro timeSet dtTail Tail far zeroExtend hzeroExtend J
  obtain ⟨readTail, Fout, hRead, hReadJ, hReadAE, hJReadAE, hJNorm, hReadNorm,
      hFoutAdj, hFoutNorm, hFoutAE, hJRFout, hAfterRead⟩ := hTail zeroExtend hzeroExtend
  refine ⟨readTail, Fout, hRead, hReadJ, hReadAE, hJReadAE, hJNorm, hReadNorm,
    hFoutAdj, hFoutNorm, hFoutAE, hJRFout, ?_⟩
  intro transfer Pp Pm Ppn Pmn
  obtain ⟨hPadj, hPpNorm, hPmNorm, hPpair, hPlimit, hPhysical⟩ := hAfterRead
  refine ⟨hPadj, hPpNorm, hPmNorm, hPpair, hPlimit, ?_⟩
  intro A _ _ U
  obtain ⟨Gp, Gm, Gpn, Gmn, hG, hGn, hGpNorm, hGmNorm, hGadj, hGcompact, hGlimit,
      hPatchMultipliers⟩ := hPhysical A U
  refine ⟨Gp, Gm, Gpn, Gmn, hG, hGn, hGpNorm, hGmNorm, hGadj, hGcompact, hGlimit, ?_⟩
  intro body ρ Rhs
  obtain ⟨F1, F2, Z0, Z1, Z2, hF1, hF2, hZ0, hZ1, hZ2, hPatchJets⟩ := hPatchMultipliers
  refine ⟨F1, F2, Z0, Z1, Z2, hF1, hF2, hZ0, hZ1, hZ2, ?_⟩
  obtain ⟨Vp, Vm, Dp, Dm, hVp, hVm, hDp, hDm, hVpAE, hVmAE, hDpAE, hDmAE, hPatchGraphs⟩ :=
    hPatchJets
  refine ⟨Vp, Vm, Dp, Dm, hVp, hVm, hDp, hDm, hVpAE, hVmAE, hDpAE, hDmAE, ?_⟩
  intro Eplus Eminus Hplus Hminus C0 Z
  obtain ⟨hEcP, hEcM, hHcP, hHcM, hC0AE, hZAE, Wp, Wm, Wbp, Wbm,
      hWp0, hWm0, hWpN, hWmN, hWbp0, hWbm0, hWbpN, hWbmN,
      Ep, Em, Hp, Hm, hEp, hEm, hHp, hHm, hPhysAE⟩ := hPatchGraphs
  refine ⟨hEcP, hEcM, hHcP, hHcM, hC0AE, hZAE, Wp, Wm, Wbp, Wbm,
    hWp0, hWm0, hWpN, hWmN, hWbp0, hWbm0, hWbpN, hWbmN,
    Ep, Em, Hp, Hm, hEp, hEm, hHp, hHm, hPhysAE, ?_⟩
  intro Kfp Kfm Kbp Kbm

  -- The actual derivative multipliers are the compact multiplier witnesses of B1134.
  have hFar : ContDiff ℝ ∞ far := Real.contDiff_sin.comp phase_smooth
  have hBody : ContDiff ℝ ∞ body := Real.contDiff_cos.comp phase_smooth
  have hFarAE : IsMultiplier Fout far := hFoutAE
  have hBodyAE : IsMultiplier Z0 body := hZ0
  have hLocalized (M : L →L[ℂ] L) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
      (hs : tsupport c ⊆ Icc (2 : ℝ) 3) (hM : IsMultiplier M c) :
      IsCompactOperator (M.comp T0) ∧ IsCompactOperator (M.comp Tt) := by
    have hC : HasCompactSupport c := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
    obtain ⟨M', hM', h₀, h₁⟩ := hCompact c hc hC
    have hEq : M' = M := by
      ext1 f
      exact Lp.ext ((hM' f).trans (hM f).symm)
    exact hEq ▸ ⟨h₀, h₁⟩
  have hFar1 : tsupport (deriv far) ⊆ Icc (2 : ℝ) 3 := transition_deriv_support Real.sin
  have hBody1 : tsupport (deriv body) ⊆ Icc (2 : ℝ) 3 := transition_deriv_support Real.cos
  obtain ⟨hF1v, hF1t⟩ := hLocalized F1 (deriv far) (smooth_deriv hFar) hFar1 hF1
  obtain ⟨hF2v, _⟩ := hLocalized F2 (deriv (deriv far)) (smooth_deriv (smooth_deriv hFar))
    (tsupport_deriv_subset.trans hFar1) hF2
  obtain ⟨hZ1v, hZ1t⟩ := hLocalized Z1 (deriv body) (smooth_deriv hBody) hBody1 hZ1
  obtain ⟨hZ2v, _⟩ := hLocalized Z2 (deriv (deriv body)) (smooth_deriv (smooth_deriv hBody))
    (tsupport_deriv_subset.trans hBody1) hZ2
  let drift : ℂ := ((2 * kappa : ℝ) : ℂ)
  have hOppCoeff (M1 M2 : L →L[ℂ] L) : M2 - drift • M1 = M2 + (-drift) • M1 := by
    match_scalars <;> ring
  have hKfp : Kfp = cutoffDefect F1 F2 drift Tt T0 := rfl
  have hKbp : Kbp = cutoffDefect Z1 Z2 drift Tt T0 := rfl
  have hKfm : Kfm = cutoffDefect F1 F2 (-drift) Tt T0 := by
    change ((-2 : ℂ) • F1).comp Tt - (F2 - drift • F1).comp T0 =
      ((-2 : ℂ) • F1).comp Tt - (F2 + (-drift) • F1).comp T0
    rw [hOppCoeff]
  have hKbm : Kbm = cutoffDefect Z1 Z2 (-drift) Tt T0 := by
    change ((-2 : ℂ) • Z1).comp Tt - (Z2 - drift • Z1).comp T0 =
      ((-2 : ℂ) • Z1).comp Tt - (Z2 + (-drift) • Z1).comp T0
    rw [hOppCoeff]
  have hCompactDefect (M1 M2 : L →L[ℂ] L) (d : ℂ)
      (ht : IsCompactOperator (M1.comp Tt)) (hv : IsCompactOperator (M1.comp T0))
      (hvv : IsCompactOperator (M2.comp T0)) :
      IsCompactOperator (cutoffDefect M1 M2 d Tt T0) := by
    change IsCompactOperator (fun f : L => (-2 : ℂ) • M1 (Tt f) -
      (M2 (T0 f) + d • M1 (T0 f)))
    exact (ht.smul (-2 : ℂ)).sub (hvv.add (hv.smul d))
  have hCKfp : IsCompactOperator Kfp := hKfp ▸ hCompactDefect F1 F2 drift hF1t hF1v hF2v
  have hCKfm : IsCompactOperator Kfm := hKfm ▸ hCompactDefect F1 F2 (-drift) hF1t hF1v hF2v
  have hCKbp : IsCompactOperator Kbp := hKbp ▸ hCompactDefect Z1 Z2 drift hZ1t hZ1v hZ2v
  have hCKbm : IsCompactOperator Kbm := hKbm ▸ hCompactDefect Z1 Z2 (-drift) hZ1t hZ1v hZ2v

  -- Apply the product formula to an arbitrary input of the very same Fourier graph.
  let idL := ContinuousLinearMap.id ℂ L
  let Gfar := cutoffInput T0 Tt Ttt Tww Fout F1 F2 idL
  let Gbody := cutoffInput T0 Tt Ttt Tww Z0 Z1 Z2 idL
  have hGraphFar (N : L →L[ℂ] L) (d : ℂ)
      (hN : N = Tww - Ttt - d • Tt - ((kappa ^ 2 : ℝ) : ℂ) • T0) :
      T0.comp Gfar = Fout.comp T0 ∧ N.comp Gfar = Fout.comp N + cutoffDefect F1 F2 d Tt T0 := by
    obtain ⟨h0, _, hNcut⟩ := cutoff_input_graph b TB (freq e) hTB T0 Tt Ttt Tww
      N Fout F1 F2 d _ hN hJets hRecover far hFar hFarAE hF1 hF2 idL
    exact ⟨h0, hNcut⟩
  have hGraphBody (N : L →L[ℂ] L) (d : ℂ)
      (hN : N = Tww - Ttt - d • Tt - ((kappa ^ 2 : ℝ) : ℂ) • T0) :
      T0.comp Gbody = Z0.comp T0 ∧ N.comp Gbody = Z0.comp N + cutoffDefect Z1 Z2 d Tt T0 := by
    obtain ⟨h0, _, hNcut⟩ := cutoff_input_graph b TB (freq e) hTB T0 Tt Ttt Tww
      N Z0 Z1 Z2 d _ hN hJets hRecover body hBody hBodyAE hZ1 hZ2 idL
    exact ⟨h0, hNcut⟩
  have hGfar0 : T0.comp Gfar = Fout.comp T0 := (hGraphFar B drift hBformula).1
  have hGbody0 : T0.comp Gbody = Z0.comp T0 := (hGraphBody B drift hBformula).1
  have hGfp : B.comp Gfar = Fout.comp B + Kfp := hKfp ▸ (hGraphFar B drift hBformula).2
  have hGfm : Bo.comp Gfar = Fout.comp Bo + Kfm := hKfm ▸ (hGraphFar Bo (-drift) hBoformula).2
  have hGbp : B.comp Gbody = Z0.comp B + Kbp := hKbp ▸ (hGraphBody B drift hBformula).2
  have hGbm : Bo.comp Gbody = Z0.comp Bo + Kbm := hKbm ▸ (hGraphBody Bo (-drift) hBoformula).2
  refine ⟨hCKfp, hCKfm, hCKbp, hCKbm, Gfar, Gbody, hGfar0, hGbody0,
    hGfp, hGfm, hGbp, hGbm, ?_⟩
  intro Gsq Gover
  have hFarValue (f : L) : T0 (Gfar f) = Fout (T0 f) := DFunLike.congr_fun hGfar0 f
  have hBodyValue (f : L) : T0 (Gbody f) = Z0 (T0 f) := DFunLike.congr_fun hGbody0 f
  have hGsqAE (f : L) : (fun t : ℝ => T0 (Gsq f) t) =ᵐ[dt]
      fun t => ((far t ^ 2 : ℝ) : ℂ) • T0 f t := by
    change (fun t : ℝ => T0 (Gfar (Gfar f)) t) =ᵐ[dt] _
    rw [hFarValue (Gfar f), hFarValue f]
    filter_upwards [hFarAE (Fout (T0 f)), hFarAE (T0 f)] with t h₁ h₂
    rw [h₁, h₂, smul_smul, ← Complex.ofReal_mul, pow_two]
  have hGoverAE (f : L) : (fun t : ℝ => T0 (Gover f) t) =ᵐ[dt]
      fun t => ((body t * far t ^ 2 : ℝ) : ℂ) • T0 f t := by
    change (fun t : ℝ => T0 (Gbody (Gsq f)) t) =ᵐ[dt] _
    rw [hBodyValue]
    filter_upwards [hBodyAE (T0 (Gsq f)), hGsqAE f] with t h₁ h₂
    rw [h₁, h₂, smul_smul, ← Complex.ofReal_mul]

  have hT0Inj : Function.Injective T0 := by
    intro f g hfg
    apply F.injective
    apply Lp.ext
    filter_upwards [hT0 f, hT0 g] with a hf hg
    have hq : 0 < q a := by
      dsimp [q, normalWeight]
      positivity
    have hqC : (q a : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hVal : F (T0 f) a = F (T0 g) a := by rw [hfg]
    exact mul_left_cancel₀ (inv_ne_zero hqC) (hf.symm.trans (hVal.trans hg))
  have hJAE (x : Tail) : (fun t : ℝ => J x t) =ᵐ[dt] timeSet.indicator (fun t => x t) :=
    hzeroExtend x
  have hLiftBody (f : Tail) : J (Z f) = Z0 (J f) := by
    change J (readTail (Z0 (J f))) = Z0 (J f)
    apply Lp.ext
    filter_upwards [hJReadAE (Z0 (J f)), hBodyAE (J f), hJAE f] with t hReadback hMul hExt
    rw [hReadback]
    by_cases ht : t ∈ timeSet
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht, hMul, hExt, Set.indicator_of_notMem ht, smul_zero]
  have hPatchBody (W Wb : Tail →L[ℂ] L) (P : Tail →L[ℂ] Tail)
      (hW : T0.comp W = J.comp P) (hWb : T0.comp Wb = J.comp (Z.comp P)) :
      Wb = Gbody.comp W := by
    ext1 f
    apply hT0Inj
    calc
      T0 (Wb f) = J (Z (P f)) := DFunLike.congr_fun hWb f
      _ = Z0 (J (P f)) := hLiftBody (P f)
      _ = Z0 (T0 (W f)) := congrArg Z0 (DFunLike.congr_fun hW f).symm
      _ = T0 (Gbody (W f)) := (hBodyValue (W f)).symm
  have hWbpComp : Wbp = Gbody.comp Wp := hPatchBody Wp Wbp Pp hWp0 hWbp0
  have hWbmComp : Wbm = Gbody.comp Wm := hPatchBody Wm Wbm Pm hWm0 hWbm0

  refine ⟨hGsqAE, hGoverAE, hWbpComp, hWbmComp, ?_⟩
  intro LpDef LmDef LbpDef LbmDef
  have hJRF : J.comp (readTail.comp Fout) = Fout := hJRFout
  have hReadEq : readTail = J.adjoint := hRead
  have hFoutSelf : Fout.adjoint = Fout := hFoutAdj
  have hFJR : Fout.comp (J.comp readTail) = Fout := by
    have h := congrArg (fun X : L →L[ℂ] L => X.adjoint) hJRF
    simp only [ContinuousLinearMap.adjoint_comp, hReadEq, hFoutSelf,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] at h
    simpa only [hReadEq] using h
  have hTailLeft (N I K : L →L[ℂ] L) (W : Tail →L[ℂ] L) (P : Tail →L[ℂ] Tail)
      (hInv : I.comp N = ContinuousLinearMap.id ℂ L)
      (hN : N.comp Gfar = Fout.comp N + K)
      (hP : P = transfer (T0.comp I)) (hW : T0.comp W = J.comp P) :
      Gsq - W.comp (readTail.comp N) = Gfar.comp (I.comp K) := by
    have hWactual (g : Tail) : W g = Gfar (I (Rhs g)) := by
      apply hT0Inj
      have hJ : J (P g) = Fout (T0 (I (Rhs g))) := by
        rw [hP]
        exact DFunLike.congr_fun hJRF (T0 (I (Rhs g)))
      exact (DFunLike.congr_fun hW g).trans (hJ.trans (hFarValue (I (Rhs g))).symm)
    ext1 f
    have hNF : N (Gfar f) = Fout (N f) + K f := DFunLike.congr_fun hN f
    have hLeft : I (N (Gfar f)) = Gfar f := DFunLike.congr_fun hInv (Gfar f)
    have hExpand : Gfar f = I (Fout (N f)) + I (K f) := by
      rw [← hLeft, hNF, map_add]
    have hFull : Rhs (readTail (N f)) = Fout (N f) := DFunLike.congr_fun hFJR (N f)
    change Gfar (Gfar f) - W (readTail (N f)) = Gfar (I (K f))
    rw [hWactual, hFull, hExpand, map_add, add_sub_cancel_left]
  have hLp : Gsq - Wp.comp (readTail.comp B) = LpDef := hTailLeft B Ip Kfp Wp Pp hIpB hGfp rfl hWp0
  have hLm : Gsq - Wm.comp (readTail.comp Bo) = LmDef := hTailLeft Bo Im Kfm Wm Pm hImBo hGfm rfl hWm0
  have hBodyLeft (N : L →L[ℂ] L) (W Wb : Tail →L[ℂ] L) (D : L →L[ℂ] L)
      (hb : Wb = Gbody.comp W) (hD : Gsq - W.comp (readTail.comp N) = D) :
      Gover - Wb.comp (readTail.comp N) = Gbody.comp D := by
    ext1 f
    have hf : Gsq f - W (readTail (N f)) = D f := DFunLike.congr_fun hD f
    rw [hb]
    change Gbody (Gsq f) - Gbody (W (readTail (N f))) = Gbody (D f)
    rw [← map_sub, hf]
  have hLbp : Gover - Wbp.comp (readTail.comp B) = LbpDef := hBodyLeft B Wp Wbp LpDef hWbpComp hLp
  have hLbm : Gover - Wbm.comp (readTail.comp Bo) = LbmDef := hBodyLeft Bo Wm Wbm LmDef hWbmComp hLm
  have hCLp : IsCompactOperator LpDef := (hCKfp.clm_comp Ip).clm_comp Gfar
  have hCLm : IsCompactOperator LmDef := (hCKfm.clm_comp Im).clm_comp Gfar
  exact ⟨hLp, hLm, hLbp, hLbm, hCLp, hCLm, hCLp.clm_comp Gbody, hCLm.clm_comp Gbody⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndPatchHasItsExactCompactLeftGraphDefects
