import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1316:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_53964e3d3c47_B1316_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev endCut (t : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))

private abbrev step (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 3 / 2))

private abbrev closedStrip (m : ℕ) : Set ℝ :=
  Icc ((3 / 2 : ℝ) + m) (3 + m)

private abbrev openStrip (m : ℕ) : Set ℝ :=
  Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m)

private abbrev stripBump (m : ℕ) (t : ℝ) : ℝ :=
  step (t - m) - step (t - (m + 1 : ℕ))

private abbrev cutPower (p : Fin 2) (t : ℝ) : ℝ :=
  endCut t ^ (p.val + 1)

private abbrev weightedStrip (p : Fin 2) (m : ℕ) (t : ℝ) : ℝ :=
  cutPower p t * stripBump m t

private theorem step_zero {t : ℝ} (ht : t ≤ 3 / 2) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_one {t : ℝ} (ht : 2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cut_zero {t : ℝ} (ht : t ≤ 2) : endCut t = 0 := by
  simp only [endCut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),
    mul_zero, Real.sin_zero]

private theorem cut_one {t : ℝ} (ht : 3 ≤ t) : endCut t = 1 := by
  simp only [endCut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 2),
    mul_one, Real.sin_pi_div_two]

private theorem stripBounds (m : ℕ) :
    IsCompact (closedStrip m) ∧ closedStrip m ⊆ openStrip m ∧ openStrip m ⊆ Ioi 1 := by
  refine ⟨isCompact_Icc, ?_, ?_⟩
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    show 1 < t
    linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]

private theorem stripTranslation (m : ℕ) :
    openStrip m = (fun t : ℝ => t + m) '' openStrip 0 ∧
      MeasurePreserving (fun t : ℝ => t + m)
        ((volume : Measure ℝ).restrict (openStrip 0))
        ((volume : Measure ℝ).restrict (openStrip m)) := by
  have hpre : (fun t : ℝ => t + m) ⁻¹' openStrip m = openStrip 0 := by
    ext t
    simp only [mem_preimage, openStrip, mem_Ioo, Nat.cast_zero, add_zero]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · ext t
    constructor
    · intro ht
      refine ⟨t - m, ?_, by ring⟩
      rw [← hpre]
      simpa only [mem_preimage, sub_add_cancel] using ht
    · rintro ⟨s, hs, rfl⟩
      rwa [← hpre] at hs
  · have ht := (measurePreserving_add_right (volume : Measure ℝ) (m : ℝ)).restrict_preimage
      (s := openStrip m) measurableSet_Ioo
    rwa [hpre] at ht

private theorem stripTelescope (N : ℕ) (t : ℝ) :
    (∑ m ∈ Finset.range N, stripBump m t) = step t - step (t - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [stripBump]
    ring

private theorem bumpTranslation (m : ℕ) (t : ℝ) :
    stripBump m t = stripBump 0 (t - m) := by
  simp only [stripBump, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, zero_add]
  rw [sub_add_eq_sub_sub]

private theorem bumpProperties (m : ℕ) (t : ℝ) :
    stripBump m t = stripBump 0 (t - m) ∧ 0 ≤ stripBump m t ∧ stripBump m t ≤ 1 := by
  refine ⟨bumpTranslation m t, ?_, ?_⟩
  · apply sub_nonneg.mpr
    apply Real.smoothTransition.monotone
    push_cast
    linarith
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)
      |>.trans (Real.smoothTransition.le_one _)

private theorem bumpSupport (m : ℕ) : tsupport (stripBump m) ⊆ closedStrip m := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  apply ht
  change ¬ ((3 / 2 : ℝ) + m ≤ t ∧ t ≤ 3 + m) at h
  simp only [stripBump, Nat.cast_add, Nat.cast_one]
  by_cases hlow : t < (3 / 2 : ℝ) + m
  · rw [step_zero (by linarith), step_zero (by linarith), sub_self]
  · have hhigh : 3 + (m : ℝ) < t := lt_of_not_ge fun hu =>
      h ⟨le_of_not_gt hlow, hu⟩
    rw [step_one (by linarith), step_one (by linarith), sub_self]

private theorem cutPower_smooth (p : Fin 2) : ContDiff ℝ ∞ (cutPower p) := by
  unfold cutPower endCut
  fun_prop

private theorem bump_smooth (m : ℕ) : ContDiff ℝ ∞ (stripBump m) := by
  unfold stripBump step
  fun_prop

private theorem stripSmoothSupport (p : Fin 2) (m : ℕ) :
    ContDiff ℝ ∞ (weightedStrip p m) ∧
      tsupport (weightedStrip p m) ⊆ closedStrip m ∧
      tsupport (deriv (weightedStrip p m)) ⊆ closedStrip m ∧
      tsupport (deriv (deriv (weightedStrip p m))) ⊆ closedStrip m := by
  have hs : tsupport (weightedStrip p m) ⊆ closedStrip m :=
    tsupport_mul_subset_right.trans (bumpSupport m)
  have hs' : tsupport (deriv (weightedStrip p m)) ⊆ closedStrip m :=
    tsupport_deriv_subset.trans hs
  exact ⟨(cutPower_smooth p).mul (bump_smooth m), hs, hs', tsupport_deriv_subset.trans hs'⟩

private theorem stripSum (p : Fin 2) (t : ℝ) :
    HasSum (fun m : ℕ => weightedStrip p m t) (cutPower p t) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hz : ∀ m ∉ Finset.range N, weightedStrip p m t = 0 := by
    intro m hm
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_gt (fun h => hm (Finset.mem_range.mpr h))
    simp only [weightedStrip, stripBump, Nat.cast_add, Nat.cast_one,
      step_zero (by linarith : t - (m : ℝ) ≤ 3 / 2),
      step_zero (by linarith : t - ((m : ℝ) + 1) ≤ 3 / 2), sub_self, mul_zero]
  have hs : HasSum (fun m : ℕ => weightedStrip p m t)
      (∑ m ∈ Finset.range N, weightedStrip p m t) :=
    hasSum_sum_of_ne_finset_zero hz
  have hsum : (∑ m ∈ Finset.range N, weightedStrip p m t) = cutPower p t := by
    simp only [weightedStrip, ← Finset.mul_sum, stripTelescope,
      step_zero (by linarith : t - (N : ℝ) ≤ 3 / 2), sub_zero]
    by_cases ht : t ≤ 2
    · simp [cutPower, cut_zero ht]
    · rw [step_one (le_of_lt (lt_of_not_ge ht)), mul_one]
  rwa [hsum] at hs

private theorem stripOverlap (I : Finset ℕ) (t : ℝ) :
    (I.filter (fun m => t ∈ openStrip m)).card ≤ 2 := by
  let J := I.filter (fun m => t ∈ openStrip m)
  change J.card ≤ 2
  by_cases hJ : J.Nonempty
  · let n := J.min' hJ
    have hn : t ∈ openStrip n := (Finset.mem_filter.mp (J.min'_mem hJ)).2
    have hsub : J ⊆ {n, n + 1} := by
      intro m hm
      have hnm := J.min'_le m hm
      have hmt : t ∈ openStrip m := (Finset.mem_filter.mp hm).2
      have hbound : (m : ℝ) < (n : ℝ) + 2 := by linarith [hn.2, hmt.1]
      have hm2 : m < n + 2 := by exact_mod_cast hbound
      have hcases : m = n ∨ m = n + 1 := by change n ≤ m at hnm; omega
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hcases
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair (by omega : n ≠ n + 1)])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

run_cmd recordBoundary "PARTITION"

private theorem cutPowerDerivCompact (p : Fin 2) : HasCompactSupport (deriv (cutPower p)) := by
  apply (isCompact_Icc : IsCompact (Icc (2 : ℝ) 3)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  apply ht
  change ¬ ((2 : ℝ) ≤ t ∧ t ≤ 3) at h
  by_cases hlow : t < 2
  · have hconst : cutPower p =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlow] with s hs
      simp [cutPower, cut_zero (le_of_lt hs)]
    exact hconst.deriv_eq.trans (deriv_const t _)
  · have hhigh : 3 < t := lt_of_not_ge fun hu => h ⟨le_of_not_gt hlow, hu⟩
    have hconst : cutPower p =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hhigh] with s hs
      simp [cutPower, cut_one (le_of_lt hs)]
    exact hconst.deriv_eq.trans (deriv_const t _)

private theorem bumpCompact : HasCompactSupport (stripBump 0) :=
  (stripBounds 0).1.of_isClosed_subset (isClosed_tsupport _) (bumpSupport 0)

private theorem absBound (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  simpa only [Real.norm_eq_abs] using hf.bounded_above_of_compact_support hc

private theorem productJetBound {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : 0 ≤ M)
    (bf : ∀ t, |f t| ≤ M ∧ |deriv f t| ≤ M ∧ |deriv (deriv f) t| ≤ M)
    (bg : ∀ t, |g t| ≤ M ∧ |deriv g t| ≤ M ∧ |deriv (deriv g) t| ≤ M) (t : ℝ) :
    |f t * g t| ≤ 1 + 4 * M ^ 2 ∧
      |deriv (fun s => f s * g s) t| ≤ 1 + 4 * M ^ 2 ∧
      |deriv (deriv (fun s => f s * g s)) t| ≤ 1 + 4 * M ^ 2 := by
  obtain ⟨dF, smoothDF⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨dG, smoothDG⟩ := contDiff_infty_iff_deriv.mp hg
  have ddF := (contDiff_infty_iff_deriv.mp smoothDF).1
  have ddG := (contDiff_infty_iff_deriv.mp smoothDG).1
  have hD : deriv (fun s => f s * g s) =
      fun s => deriv f s * g s + f s * deriv g s :=
    funext fun s => deriv_fun_mul (dF s) (dG s)
  have hDD : deriv (deriv (fun s => f s * g s)) t =
      (deriv (deriv f) t * g t + deriv f t * deriv g t) +
        (deriv f t * deriv g t + f t * deriv (deriv g) t) := by
    rw [hD, deriv_fun_add ((ddF t).fun_mul (dG t)) ((dF t).fun_mul (ddG t)),
      deriv_fun_mul (ddF t) (dG t), deriv_fun_mul (dF t) (ddG t)]
  have hmul (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) : |a * b| ≤ M ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul ha hb (abs_nonneg _) hM
  obtain ⟨bf0, bf1, bf2⟩ := bf t
  obtain ⟨bg0, bg1, bg2⟩ := bg t
  have h0 := hmul _ _ bf0 bg0
  have h1 := (abs_add_le _ _).trans (add_le_add (hmul _ _ bf1 bg0) (hmul _ _ bf0 bg1))
  have h2Left := (abs_add_le _ _).trans (add_le_add (hmul _ _ bf2 bg0) (hmul _ _ bf1 bg1))
  have h2Right := (abs_add_le _ _).trans (add_le_add (hmul _ _ bf1 bg1) (hmul _ _ bf0 bg2))
  rw [hDD, hD]
  exact ⟨by nlinarith [sq_nonneg M], by nlinarith [sq_nonneg M],
    (abs_add_le _ _).trans ((add_le_add h2Left h2Right).trans (by linarith))⟩

private theorem uniformStripBound : ∃ C : ℝ, 0 < C ∧ ∀ p m t,
    |weightedStrip p m t| ≤ C ∧ |deriv (weightedStrip p m) t| ≤ C ∧
    |deriv (deriv (weightedStrip p m)) t| ≤ C := by
  have hd (p : Fin 2) : ContDiff ℝ ∞ (deriv (cutPower p)) :=
    (contDiff_infty_iff_deriv.mp (cutPower_smooth p)).2
  have hdd (p : Fin 2) : ContDiff ℝ ∞ (deriv (deriv (cutPower p))) :=
    (contDiff_infty_iff_deriv.mp (hd p)).2
  choose M1 hM1 using fun p => absBound _ (hd p).continuous (cutPowerDerivCompact p)
  choose M2 hM2 using fun p => absBound _ (hdd p).continuous (cutPowerDerivCompact p).deriv
  have db : ContDiff ℝ ∞ (deriv (stripBump 0)) := (contDiff_infty_iff_deriv.mp (bump_smooth 0)).2
  have ddb : ContDiff ℝ ∞ (deriv (deriv (stripBump 0))) := (contDiff_infty_iff_deriv.mp db).2
  obtain ⟨N1, hN1⟩ := absBound _ db.continuous bumpCompact.deriv
  obtain ⟨N2, hN2⟩ := absBound _ ddb.continuous bumpCompact.deriv.deriv
  let M := max 1 (max N1 (max N2 (∑ p : Fin 2, (|M1 p| + |M2 p|))))
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  refine ⟨1 + 4 * M ^ 2, by positivity, ?_⟩
  intro p m t
  apply productJetBound (cutPower_smooth p) (bump_smooth m) hM _ _ t
  · intro s
    have htotal : |M1 p| + |M2 p| ≤ M :=
      (Finset.single_le_sum (f := fun q : Fin 2 => |M1 q| + |M2 q|)
        (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p)).trans
        ((le_max_right N2 _).trans ((le_max_right N1 _).trans (le_max_right 1 _)))
    refine ⟨?_, (hM1 p s).trans ?_, (hM2 p s).trans ?_⟩
    · exact (show |cutPower p s| ≤ 1 by
        rw [cutPower, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)).trans (le_max_left _ _)
    · linarith [le_abs_self (M1 p), abs_nonneg (M2 p)]
    · linarith [le_abs_self (M2 p), abs_nonneg (M1 p)]
  · intro s
    have hB : stripBump m = fun z => stripBump 0 (z - m) := funext (bumpTranslation m)
    have hD : deriv (stripBump m) = fun z => deriv (stripBump 0) (z - m) := by
      rw [hB]
      exact funext fun z => deriv_comp_sub_const (stripBump 0) (m : ℝ) z
    have hDD : deriv (deriv (stripBump m)) s = deriv (deriv (stripBump 0)) (s - m) := by
      rw [hD, deriv_comp_sub_const]
    have hb := bumpProperties m s
    rw [abs_of_nonneg hb.2.1, hDD, hD]
    exact ⟨hb.2.2.trans (le_max_left _ _),
      (hN1 _).trans ((le_max_left _ _).trans (le_max_right 1 _)),
      (hN2 _).trans ((le_max_left _ _).trans ((le_max_right N1 _).trans (le_max_right 1 _)))⟩

run_cmd recordBoundary "UNIFORM_JETS"

private theorem timeMeasureBound :
    Measure.sum (fun m => (volume : Measure ℝ).restrict (openStrip m)) ≤
      (2 : ℝ≥0∞) • (volume : Measure ℝ) := by
  classical
  refine Measure.le_iff.2 fun U hU => ?_
  rw [Measure.sum_apply _ hU, Measure.smul_apply, smul_eq_mul, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro I
  calc
    (∑ m ∈ I, ((volume : Measure ℝ).restrict (openStrip m)) U) =
        ∫⁻ t, ∑ m ∈ I, (U ∩ openStrip m).indicator (fun _ => (1 : ℝ≥0∞)) t := by
      rw [lintegral_finsetSum I (fun m _ => measurable_const.indicator
        (hU.inter measurableSet_Ioo))]
      apply Finset.sum_congr rfl
      intro m _
      rw [Measure.restrict_apply hU, lintegral_indicator_const
        (hU.inter measurableSet_Ioo), one_mul]
    _ ≤ ∫⁻ t, U.indicator (fun _ => (2 : ℝ≥0∞)) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ U
      · rw [Set.indicator_of_mem ht]
        have hterm (m : ℕ) : (U ∩ openStrip m).indicator (fun _ => (1 : ℝ≥0∞)) t =
            if t ∈ openStrip m then 1 else 0 := by
          by_cases hm : t ∈ openStrip m <;> simp [ht, hm]
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        simpa using (show (((I.filter fun m => t ∈ openStrip m).card : ℕ) : ℝ≥0∞) ≤ 2 by
          exact_mod_cast stripOverlap I t)
      · simp [ht]
    _ = (2 : ℝ≥0∞) * (volume : Measure ℝ) U := lintegral_indicator_const hU _

private theorem productStripBound (P : Type u) [MeasurableSpace P] (μ : Measure P)
    [SFinite μ] :
    let cyl := μ.prod (volume : Measure ℝ);
    let slab := fun m => μ.prod ((volume : Measure ℝ).restrict (openStrip m));
    (∀ m : ℕ, MeasurePreserving (fun z : P × ℝ => (z.1, z.2 + m)) (slab 0) (slab m)) ∧
    Measure.sum slab ≤ (2 : ℝ≥0∞) • cyl ∧
    ∀ h : P × ℝ → ℝ≥0∞, Measurable h →
      (∑' m, ∫⁻ z, h z ∂slab m) ≤ (2 : ℝ≥0∞) * (∫⁻ z, h z ∂cyl) := by
  intro cyl slab
  have hbound : Measure.sum slab ≤ (2 : ℝ≥0∞) • cyl := by
    change Measure.sum (fun m => μ.prod ((volume : Measure ℝ).restrict (openStrip m))) ≤ _
    rw [← Measure.prod_sum_right, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl timeMeasureBound
  refine ⟨fun m => (MeasurePreserving.id μ).prod (stripTranslation m).2, hbound, ?_⟩
  intro h _
  rw [← lintegral_sum_measure]
  calc
    ∫⁻ z, h z ∂Measure.sum slab ≤ ∫⁻ z, h z ∂((2 : ℝ≥0∞) • cyl) :=
      lintegral_mono' hbound le_rfl
    _ = (2 : ℝ≥0∞) * (∫⁻ z, h z ∂cyl) := lintegral_smul_measure _ _

run_cmd recordBoundary "PRODUCT_MEASURE"

theorem the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition :
let dt := (volume : Measure ℝ);
let state := Real.smoothTransition;
let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * state (t - 2));
let step := fun t : ℝ => state (2 * (t - 3 / 2));
let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
let b := fun (m : ℕ) (t : ℝ) => step (t - m) - step (t - (m + 1 : ℕ));
let c := fun (power : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (power.val + 1) * b m t;
(∀ m, IsCompact (A m) ∧ A m ⊆ B m ∧ B m ⊆ Ioi 1) ∧
(∀ m, B m = (fun t : ℝ => t + m) '' B 0 ∧
  MeasurePreserving (fun t : ℝ => t + m) (dt.restrict (B 0)) (dt.restrict (B m))) ∧
(∀ N : ℕ, ∀ t : ℝ, (∑ m ∈ Finset.range N, b m t) = step t - step (t - N)) ∧
(∀ m t, b m t = b 0 (t - m) ∧ 0 ≤ b m t ∧ b m t ≤ 1) ∧
(∀ power m, ContDiff ℝ ∞ (c power m) ∧
  tsupport (c power m) ⊆ A m ∧
  tsupport (deriv (c power m)) ⊆ A m ∧
  tsupport (deriv (deriv (c power m))) ⊆ A m) ∧
(∀ power (t : ℝ), HasSum (fun m : ℕ => c power m t) (cut t ^ (power.val + 1))) ∧
(∀ (I : Finset ℕ) (t : ℝ), (I.filter (fun m => t ∈ B m)).card ≤ 2) ∧
(∃ C : ℝ, 0 < C ∧ ∀ power m t,
  |c power m t| ≤ C ∧ |deriv (c power m) t| ≤ C ∧
    |deriv (deriv (c power m)) t| ≤ C) ∧
Measure.sum (fun m => dt.restrict (B m)) ≤ (2 : ℝ≥0∞) • dt ∧
∀ (P : Type u) [MeasurableSpace P] (μ : Measure P) [SFinite μ],
  let cyl := μ.prod dt;
  let slab := fun m => μ.prod (dt.restrict (B m));
  (∀ m : ℕ, MeasurePreserving (fun z : P × ℝ => (z.1,z.2 + m)) (slab 0) (slab m)) ∧
  Measure.sum slab ≤ (2 : ℝ≥0∞) • cyl ∧
  ∀ h : P × ℝ → ℝ≥0∞, Measurable h →
    (∑' m, ∫⁻ z, h z ∂slab m) ≤ (2 : ℝ≥0∞) * (∫⁻ z, h z ∂cyl) := by
  exact ⟨stripBounds, stripTranslation, stripTelescope, bumpProperties,
    stripSmoothSupport, stripSum, stripOverlap, uniformStripBound, timeMeasureBound,
    productStripBound⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
