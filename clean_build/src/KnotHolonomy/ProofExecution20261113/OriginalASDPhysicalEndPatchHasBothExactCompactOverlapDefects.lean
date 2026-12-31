import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTailInverseHasItsCompactOverlapTimeJets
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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndPatchHasBothExactCompactOverlapDefects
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

private def overlap (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 5/4)) * Real.smoothTransition (9/2 - t)

private theorem overlap_smooth : ContDiff ℝ ∞ overlap :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem overlap_support : tsupport overlap ⊆ Icc (5/4) (9/2) := by
  apply closure_minimal _ isClosed_Icc
  apply Function.support_subset_iff'.mpr
  intro t ht
  by_cases h : t < 5/4
  · simp [overlap, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (t - 5/4) ≤ 0)]
  · have h' : 9/2 < t := by
      by_contra! hn
      exact ht ⟨le_of_not_gt h, hn⟩
    simp [overlap, Real.smoothTransition.zero_of_nonpos (by linarith : 9/2 - t ≤ 0)]

private theorem overlap_one_on {t : ℝ} (ht : t ∈ Ioo (7/4 : ℝ) (7/2)) :
    overlap t = 1 := by
  rcases ht with ⟨hl, hr⟩
  simp [overlap, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (t - 5/4)),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 9/2 - t)]

private theorem overlap_plateau {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    overlap t = 1 ∧ deriv overlap t = 0 := by
  have hinside : t ∈ Ioo (7/4 : ℝ) (7/2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq : overlap =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hinside] with x hx
    exact overlap_one_on hx
  exact ⟨overlap_one_on hinside, by simpa using heq.deriv_eq⟩

private theorem smooth_deriv {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (deriv c) :=
  (contDiff_succ_iff_deriv.mp (by simpa using hc)).2.2

private theorem zero_off_tsupport {g : ℝ → ℝ} {s : Set ℝ} (hs : tsupport g ⊆ s) :
    ∀ t ∉ s, g t = 0 :=
  Function.support_subset_iff'.mp (subset_closure.trans hs)

private theorem support_in_tail {g : ℝ → ℝ} (hs : tsupport g ⊆ Icc (2 : ℝ) 3) :
    tsupport g ⊆ Ioi (1 : ℝ) :=
  hs.trans (fun _ ht => lt_of_lt_of_le (by norm_num) ht.1)

private theorem continuous_multiplier {V : Type u}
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

private theorem cutoffDefect_ae {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M1 M2 : Cylinder V →L[ℂ] Cylinder V} {c1 c2 : ℝ → ℝ}
    (h1 : IsMultiplier M1 c1) (h2 : IsMultiplier M2 c2) (d : ℂ)
    (Y X0 : X →L[ℂ] Cylinder V) (f : X) :
    (fun t : ℝ => cutoffDefect M1 M2 d Y X0 f t) =ᵐ[volume] fun t =>
      (-2 : ℂ) • ((c1 t : ℂ) • Y f t) -
        ((c2 t : ℂ) • X0 f t + d • ((c1 t : ℂ) • X0 f t)) := by
  filter_upwards [
    Lp.coeFn_sub ((-2 : ℂ) • M1 (Y f)) (M2 (X0 f) + d • M1 (X0 f)),
    Lp.coeFn_smul (-2 : ℂ) (M1 (Y f)),
    Lp.coeFn_add (M2 (X0 f)) (d • M1 (X0 f)),
    Lp.coeFn_smul d (M1 (X0 f)), h1 (Y f), h1 (X0 f), h2 (X0 f)] with t hs hn ha hd hy hx hw
  change (((-2 : ℂ) • M1 (Y f)) - (M2 (X0 f) + d • M1 (X0 f))) t = _
  rw [hs, Pi.sub_apply, hn, Pi.smul_apply, ha, Pi.add_apply, hd, Pi.smul_apply, hy, hx, hw]

private theorem cutoffDefect_off {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M1 M2 : Cylinder V →L[ℂ] Cylinder V} {c1 c2 : ℝ → ℝ} {s : Set ℝ}
    (h1 : IsMultiplier M1 c1) (h2 : IsMultiplier M2 c2)
    (hz1 : ∀ t ∉ s, c1 t = 0) (hz2 : ∀ t ∉ s, c2 t = 0)
    (d : ℂ) (Y X0 : X →L[ℂ] Cylinder V) (f : X) :
    ∀ᵐ t ∂volume, t ∉ s → cutoffDefect M1 M2 d Y X0 f t = 0 := by
  filter_upwards [cutoffDefect_ae h1 h2 d Y X0 f] with t ht hn
  rw [ht]
  simp [hz1 t hn, hz2 t hn]

private theorem multiplier_eq_of_eqOn {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Cylinder V →L[ℂ] Cylinder V} {c : ℝ → ℝ} {s : Set ℝ}
    (hM : IsMultiplier M c) (hzero : ∀ t ∉ s, c t = 0)
    {x y : Cylinder V} (hxy : ∀ᵐ t ∂volume, t ∈ s → x t = y t) :
    M x = M y := by
  apply Lp.ext
  filter_upwards [hM x, hM y, hxy] with t hx hy ht
  rw [hx, hy]
  by_cases hs : t ∈ s
  · rw [ht hs]
  · simp [hzero t hs]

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


theorem the_same_physical_end_patch_has_both_exact_normal_and_body_overlap_defects : ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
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
                            ∀ a : A, U (Ep a) = Eplus (U a) ∧ U (Em a) = Eminus (U a) ∧
                              U (Hp a) = Hplus (U a) ∧ U (Hm a) = Hminus (U a) := by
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
    OriginalASDPhysicalTailInverseHasItsCompactOverlapTimeJets.the_same_physical_end_inverse_pair_has_actual_compact_overlap_time_jets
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
  obtain ⟨Gp, Gm, Gpn, Gmn, hG, hGn, hGpNorm, hGmNorm, hGadj, hGcompact, hGlimit, hOverlap⟩ :=
    hPhysical A U
  refine ⟨Gp, Gm, Gpn, Gmn, hG, hGn, hGpNorm, hGmNorm, hGadj, hGcompact, hGlimit, ?_⟩
  intro body ρ Rhs

  -- The cutoffs used below are the actual sine and cosine of the same transition.
  have hFar : ContDiff ℝ ∞ far := Real.contDiff_sin.comp phase_smooth
  have hBody : ContDiff ℝ ∞ body := Real.contDiff_cos.comp phase_smooth
  have hFar1 : tsupport (deriv far) ⊆ Icc (2 : ℝ) 3 := transition_deriv_support Real.sin
  have hFar2 : tsupport (deriv (deriv far)) ⊆ Icc (2 : ℝ) 3 :=
    tsupport_deriv_subset.trans hFar1
  have hBody1 : tsupport (deriv body) ⊆ Icc (2 : ℝ) 3 := transition_deriv_support Real.cos
  have hBody2 : tsupport (deriv (deriv body)) ⊆ Icc (2 : ℝ) 3 :=
    tsupport_deriv_subset.trans hBody1
  have hρ : ContDiff ℝ ∞ ρ := overlap_smooth
  have hρCompact : HasCompactSupport ρ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) overlap_support
  have hρTail : tsupport ρ ⊆ timeSet :=
    overlap_support.trans (fun _ ht => lt_of_lt_of_le (by norm_num) ht.1)
  obtain ⟨F1, hF1, hF10, hF1t⟩ :=
    hCompact (deriv far) (smooth_deriv hFar) (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hFar1)
  obtain ⟨F2, hF2, hF20, _⟩ := hCompact (deriv (deriv far)) (smooth_deriv (smooth_deriv hFar))
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hFar2)
  obtain ⟨Z0, hZ0⟩ := continuous_multiplier (V := V) body hBody.continuous 1 (fun t => by
    change ‖Real.cos (phase t)‖ ≤ 1
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  obtain ⟨Z1, hZ1, _, _⟩ :=
    hCompact (deriv body) (smooth_deriv hBody) (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hBody1)
  obtain ⟨Z2, hZ2, _, _⟩ := hCompact (deriv (deriv body)) (smooth_deriv (smooth_deriv hBody))
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hBody2)
  refine ⟨F1, F2, Z0, Z1, Z2, hF1, hF2, hZ0, hZ1, hZ2, ?_⟩
  obtain ⟨Mρ, Mcut, Mdot, _, hMρ, hMcut, hMdot, _, _, _, _, _, hVp, hVm,
      _, _, hDp, hDm, _⟩ := hOverlap ρ hρ hρCompact hρTail
  let Lρ := readTail.comp (Mρ.comp J)
  let Vp := Lρ.comp Pp
  let Vm := Lρ.comp Pm
  let D (I : L →L[ℂ] L) : Tail →L[ℂ] Tail := readTail.comp
    ((Mcut.comp (Tt.comp I) + Mdot.comp (T0.comp I)).comp Rhs)
  let Dp := D Ip
  let Dm := D Im
  have hLift (z : L) (hz : ∀ᵐ t ∂dt, t ∉ timeSet → z t = 0) : J (readTail z) = z := by
    apply Lp.ext
    filter_upwards [hJReadAE z, hz] with t ht hzero
    rw [ht]
    by_cases hmem : t ∈ timeSet
    · exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hmem, hzero hmem]
  have hVae (f : Tail) :
      (fun t : ℝ => J (Lρ f) t) =ᵐ[dt] fun t => (ρ t : ℂ) • J f t := by
    have hz : ∀ᵐ t ∂dt, t ∉ timeSet → Mρ (J f) t = 0 := by
      filter_upwards [hMρ (J f)] with t ht hn
      rw [ht]
      simp [zero_off_tsupport hρTail t hn]
    exact (show J (Lρ f) = Mρ (J f) from hLift _ hz) ▸ hMρ (J f)
  have hCutTail : tsupport (fun t : ℝ => ρ t * far t) ⊆ timeSet := by
    apply (closure_mono ?_).trans hρTail
    intro t ht hzero
    exact ht (by simp [hzero])
  have hDae (I : L →L[ℂ] L) (f : Tail) :
      (fun t : ℝ => J (D I f) t) =ᵐ[dt]
        fun t => ((ρ t * far t : ℝ) : ℂ) • Tt (I (Rhs f)) t +
          ((deriv (fun r : ℝ => ρ r * far r) t : ℝ) : ℂ) • (T0.comp I) (Rhs f) t := by
    let g := I (Rhs f)
    let x := T0 g
    let y := Tt g
    have hxy := ae_mul_jet hMcut hMdot x y
    have hz : ∀ᵐ t ∂dt, t ∉ timeSet → (Mcut y + Mdot x) t = 0 := by
      filter_upwards [hxy] with t ht hn
      rw [ht]
      change ((ρ t * far t : ℝ) : ℂ) • y t +
        ((deriv (fun r : ℝ => ρ r * far r) t : ℝ) : ℂ) • x t = 0
      have hz0 : ρ t * far t = 0 := zero_off_tsupport hCutTail t hn
      have hz1 : deriv (fun r : ℝ => ρ r * far r) t = 0 :=
        zero_off_tsupport (tsupport_deriv_subset.trans hCutTail) t hn
      rw [hz0, hz1]
      simp
    have hExt : J (D I f) = Mcut y + Mdot x := hLift _ hz
    rw [hExt]
    exact hxy
  refine ⟨Vp, Vm, Dp, Dm, hVp, hVm, hDp, hDm,
    fun f => hVae (Pp f), fun f => hVae (Pm f), hDae Ip, hDae Im, ?_⟩
  intro Eplus Eminus Hplus Hminus C0 Z
  have hJAE (f : Tail) : (fun t : ℝ => J f t) =ᵐ[dt] timeSet.indicator (fun t => f t) :=
    hzeroExtend f
  have hFarAE : IsMultiplier Fout far := hFoutAE
  have hRhsAE (f : Tail) : (fun t : ℝ => Rhs f t) =ᵐ[dt] fun t => (far t : ℂ) • J f t :=
    hFarAE (J f)
  have hJRF (x : L) : J (readTail (Fout x)) = Fout x :=
    DFunLike.congr_fun hJRFout x
  have hCFull (f : Tail) : J (C0 f) = Fout (Rhs f) := hJRF (Rhs f)
  have hZFull (f : Tail) : J (Z f) = Z0 (J f) := by
    apply hLift
    filter_upwards [hZ0 (J f), hJAE f] with t hmul hJ hn
    change Z0 (J f) t = 0
    rw [hmul, hJ, Set.indicator_of_notMem hn]
    exact smul_zero _

  have hCPoint (f : Tail) :
      (fun t : ℝ => C0 f t) =ᵐ[dtTail] fun t => ((far t ^ 2 : ℝ) : ℂ) • f t := by
    filter_upwards [hReadAE (Fout (Rhs f)), ae_restrict_of_ae (hFarAE (Rhs f)),
      ae_restrict_of_ae (hRhsAE f), ae_restrict_of_ae (hJAE f),
      ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with t hR hF hRhs hJ ht
    change readTail (Fout (Rhs f)) t = _
    rw [hR, hF, hRhs, hJ, Set.indicator_of_mem ht, smul_smul, ← Complex.ofReal_mul, pow_two]
  have hZPoint (f : Tail) :
      (fun t : ℝ => Z f t) =ᵐ[dtTail] fun t => (body t : ℂ) • f t := by
    filter_upwards [hReadAE (Z0 (J f)), ae_restrict_of_ae (hZ0 (J f)), ae_restrict_of_ae (hJAE f),
      ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with t hR hmul hJ ht
    change readTail (Z0 (J f)) t = _
    rw [hR, hmul, hJ, Set.indicator_of_mem ht]

  have hSign (N I : L →L[ℂ] L) (P Q Dt : Tail →L[ℂ] Tail) (d : ℂ)
      (hN : N = Tww - Ttt - d • Tt - ((kappa ^ 2 : ℝ) : ℂ) • T0)
      (hInv : N.comp I = ContinuousLinearMap.id ℂ L)
      (hP : P = transfer (T0.comp I)) (hQ : Q = Lρ.comp P) (hDt : Dt = D I)
      (hCQ : IsCompactOperator Q) (hCDt : IsCompactOperator Dt) :
      let E := readTail.comp (cutoffDefect F1 F2 d (Tt.comp (I.comp Rhs)) (T0.comp (I.comp Rhs)))
      let H := readTail.comp (cutoffDefect Z1 Z2 d (J.comp Dt) (J.comp Q))
      IsCompactOperator E ∧ IsCompactOperator H ∧
        ∃ (W Wb : Tail →L[ℂ] L),
          T0.comp W = J.comp P ∧ N.comp W = J.comp (C0 + E) ∧
          T0.comp Wb = J.comp (Z.comp P) ∧ N.comp Wb = J.comp (Z.comp (C0 + E) + H) := by
    intro E H
    let G := I.comp Rhs
    let X := T0.comp G
    let Y := Tt.comp G
    let efull := cutoffDefect F1 F2 d Y X
    let hfull := cutoffDefect Z1 Z2 d (J.comp Dt) (J.comp Q)
    have hFt : IsCompactOperator (F1.comp Y) := by
      change IsCompactOperator (fun f : Tail => F1 (Tt (G f)))
      exact hF1t.comp_clm G
    have hFv : IsCompactOperator (F1.comp X) := by
      change IsCompactOperator (fun f : Tail => F1 (T0 (G f)))
      exact hF10.comp_clm G
    have hFvv : IsCompactOperator (F2.comp X) := by
      change IsCompactOperator (fun f : Tail => F2 (T0 (G f)))
      exact hF20.comp_clm G
    have hEcompact : IsCompactOperator efull := by
      change IsCompactOperator (fun f : Tail =>
        (-2 : ℂ) • F1 (Y f) - (F2 (X f) + d • F1 (X f)))
      exact (hFt.smul (-2 : ℂ)).sub (hFvv.add (hFv.smul d))
    have hZt : IsCompactOperator (Z1.comp (J.comp Dt)) := (hCDt.clm_comp J).clm_comp Z1
    have hZv : IsCompactOperator (Z1.comp (J.comp Q)) := (hCQ.clm_comp J).clm_comp Z1
    have hZvv : IsCompactOperator (Z2.comp (J.comp Q)) := (hCQ.clm_comp J).clm_comp Z2
    have hHcompact : IsCompactOperator hfull := by
      change IsCompactOperator (fun f : Tail =>
        (-2 : ℂ) • Z1 (J (Dt f)) - (Z2 (J (Q f)) + d • Z1 (J (Q f))))
      exact (hZt.smul (-2 : ℂ)).sub (hZvv.add (hZv.smul d))
    refine ⟨hEcompact.clm_comp readTail, hHcompact.clm_comp readTail, ?_⟩
    have hEFull (f : Tail) : J (E f) = efull f :=
      hLift _ (cutoffDefect_off hF1 hF2 (zero_off_tsupport (support_in_tail hFar1))
        (zero_off_tsupport (support_in_tail hFar2)) d Y X f)
    have hHFull (f : Tail) : J (H f) = hfull f :=
      hLift _ (cutoffDefect_off hZ1 hZ2 (zero_off_tsupport (support_in_tail hBody1))
        (zero_off_tsupport (support_in_tail hBody2)) d (J.comp Dt) (J.comp Q) f)
    have hPatch (f : Tail) : J (P f) = Fout (X f) := by
      rw [hP]
      exact hJRF (X f)
    let W := cutoffInput T0 Tt Ttt Tww Fout F1 F2 G
    obtain ⟨hW0, hWt, hWN⟩ := cutoff_input_graph b TB (freq e) hTB T0 Tt Ttt Tww
      N Fout F1 F2 d _ hN hJets hRecover far hFar hFoutAE hF1 hF2 G
    have hWval (f : Tail) : T0 (W f) = J (P f) :=
      (DFunLike.congr_fun hW0 f).trans (hPatch f).symm
    have hWnorm (f : Tail) : N (W f) = J ((C0 + E) f) := by
      have hi : N (I (Rhs f)) = Rhs f := DFunLike.congr_fun hInv (Rhs f)
      have h := DFunLike.congr_fun hWN f
      change N (W f) = Fout (N (I (Rhs f))) + efull f at h
      change N (W f) = J (C0 f + E f)
      rw [h, hi, map_add, hCFull, hEFull]

    -- On the support of both body derivatives, the overlap cutoff is locally one.
    have hVmatch (f : Tail) : ∀ᵐ t ∂dt, t ∈ Icc (2 : ℝ) 3 →
        T0 (W f) t = J (Q f) t := by
      have h := hVae (P f)
      filter_upwards [h] with t ht hmem
      have hρone : ρ t = 1 := (overlap_plateau hmem).1
      rw [hWval f, hQ, show (Lρ.comp P) f = Lρ (P f) from rfl, ht, hρone]
      simp
    have hTmatch (f : Tail) : ∀ᵐ t ∂dt, t ∈ Icc (2 : ℝ) 3 →
        Tt (W f) t = J (Dt f) t := by
      have hw : (fun t : ℝ => Tt (W f) t) =ᵐ[dt]
          fun t => (far t : ℂ) • Y f t + ((deriv far t : ℝ) : ℂ) • X f t := by
        have h := DFunLike.congr_fun hWt f
        change Tt (W f) = Fout (Y f) + F1 (X f) at h
        rw [h]
        exact ae_mul_jet hFoutAE hF1 (X f) (Y f)
      have hdt := hDae I f
      filter_upwards [hw, hdt] with t hwt hdt hmem
      obtain ⟨hρone, hρzero⟩ := overlap_plateau hmem
      have hρone' : ρ t = 1 := hρone
      have hρzero' : deriv ρ t = 0 := hρzero
      have hprod : deriv (fun r : ℝ => ρ r * far r) t = deriv far t := by
        change deriv (ρ * far) t = _
        rw [deriv_mul (hρ.differentiable (by simp) t) (hFar.differentiable (by simp) t),
          hρone', hρzero']
        ring
      rw [hwt, hDt, hdt, hρone', hprod, one_mul]
      rfl

    let Wb := cutoffInput T0 Tt Ttt Tww Z0 Z1 Z2 W
    obtain ⟨hWb0, _, hWbN⟩ := cutoff_input_graph b TB (freq e) hTB T0 Tt Ttt Tww
      N Z0 Z1 Z2 d _ hN hJets hRecover body hBody hZ0 hZ1 hZ2 W
    refine ⟨W, Wb, ContinuousLinearMap.ext hWval, ContinuousLinearMap.ext hWnorm, ?_, ?_⟩
    · ext1 f
      have h := DFunLike.congr_fun hWb0 f
      change T0 (Wb f) = Z0 (T0 (W f)) at h
      change T0 (Wb f) = J (Z (P f))
      rw [h, hWval, hZFull]
    · ext1 f
      have h := DFunLike.congr_fun hWbN f
      have hbt : Z1 (Tt (W f)) = Z1 (J (Dt f)) :=
        multiplier_eq_of_eqOn hZ1 (zero_off_tsupport hBody1) (hTmatch f)
      have hbv1 : Z1 (T0 (W f)) = Z1 (J (Q f)) :=
        multiplier_eq_of_eqOn hZ1 (zero_off_tsupport hBody1) (hVmatch f)
      have hbv2 : Z2 (T0 (W f)) = Z2 (J (Q f)) :=
        multiplier_eq_of_eqOn hZ2 (zero_off_tsupport hBody2) (hVmatch f)
      have hDefect : cutoffDefect Z1 Z2 d (Tt.comp W) (T0.comp W) f = hfull f := by
        change (-2 : ℂ) • Z1 (Tt (W f)) - (Z2 (T0 (W f)) + d • Z1 (T0 (W f))) =
          (-2 : ℂ) • Z1 (J (Dt f)) - (Z2 (J (Q f)) + d • Z1 (J (Q f)))
        rw [hbt, hbv1, hbv2]
      change N (Wb f) = Z0 (N (W f)) + cutoffDefect Z1 Z2 d (Tt.comp W) (T0.comp W) f at h
      change N (Wb f) = J (Z ((C0 + E) f) + H f)
      rw [h, hWnorm, hDefect, map_add, hZFull, hHFull]

  obtain ⟨hEp, hHp, Wp, Wbp, hWp, hBp, hWbp, hBbp⟩ :=
    hSign B Ip Pp Vp Dp ((2 * kappa : ℝ) : ℂ) hBformula hBIp rfl rfl rfl hVp hDp
  obtain ⟨hEm, hHm, Wm, Wbm, hWm, hBm, hWbm, hBbm⟩ :=
    hSign Bo Im Pm Vm Dm (-((2 * kappa : ℝ) : ℂ)) hBoformula hBoIm rfl rfl rfl hVm hDm
  have hOppositeCoeff (M₁ M₂ : L →L[ℂ] L) :
      M₂ - ((2 * kappa : ℝ) : ℂ) • M₁ = M₂ + (-((2 * kappa : ℝ) : ℂ)) • M₁ := by
    match_scalars <;> ring
  have hEminusDef :
      Eminus = readTail.comp (cutoffDefect F1 F2 (-((2 * kappa : ℝ) : ℂ))
        (Tt.comp (Im.comp Rhs)) (T0.comp (Im.comp Rhs))) := by
    ext1 f
    change readTail (((-2 : ℂ) • F1) (Tt (Im (Rhs f))) -
        (F2 - ((2 * kappa : ℝ) : ℂ) • F1) (Rm (Rhs f))) =
      readTail (((-2 : ℂ) • F1) (Tt (Im (Rhs f))) -
        (F2 + (-((2 * kappa : ℝ) : ℂ)) • F1) (Rm (Rhs f)))
    rw [hOppositeCoeff]
  have hHminusDef :
      Hminus = readTail.comp (cutoffDefect Z1 Z2 (-((2 * kappa : ℝ) : ℂ))
        (J.comp Dm) (J.comp Vm)) := by
    ext1 f
    change readTail (((-2 : ℂ) • Z1) (J (Dm f)) -
        (Z2 - ((2 * kappa : ℝ) : ℂ) • Z1) (J (Vm f))) =
      readTail (((-2 : ℂ) • Z1) (J (Dm f)) -
        (Z2 + (-((2 * kappa : ℝ) : ℂ)) • Z1) (J (Vm f)))
    rw [hOppositeCoeff]
  rw [hEminusDef, hHminusDef]
  refine ⟨hEp, hEm, hHp, hHm, hCPoint, hZPoint,
    Wp, Wm, Wbp, Wbm, hWp, hWm, hBp, hBm, hWbp, hWbm, hBbp, hBbm, ?_⟩
  let realTransport := fun X : Tail →L[ℂ] Tail =>
    U.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((X.restrictScalars ℝ).comp U.toLinearIsometry.toContinuousLinearMap)
  have hTransportApply (X : Tail →L[ℂ] Tail) (a : A) :
      U (realTransport X a) = X (U a) := U.apply_symm_apply _
  have hTransportCompact (X : Tail →L[ℂ] Tail) (hX : IsCompactOperator X) :
      IsCompactOperator (realTransport X) :=
    (hX.comp_clm U.toLinearIsometry.toContinuousLinearMap).clm_comp
      U.symm.toLinearIsometry.toContinuousLinearMap
  exact ⟨realTransport _, realTransport _, realTransport _, realTransport _,
    hTransportCompact _ hEp, hTransportCompact _ hEm, hTransportCompact _ hHp, hTransportCompact _ hHm,
    fun a => ⟨hTransportApply _ a, hTransportApply _ a, hTransportApply _ a, hTransportApply _ a⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndPatchHasBothExactCompactOverlapDefects
