import KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCutoffHasItsExactFullCylinderFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
import KnotHolonomy.ProofExecution20261113.OriginalASDExactEndParametricesActOnTheirSameClosedTailGraph

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1329:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2f5be8b47898_B1329_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev capProfile (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 5 / 4))

private theorem cap_smooth : ContDiff ℝ ∞ capProfile := by
  unfold capProfile
  fun_prop

private theorem cap_range (t : ℝ) : 0 ≤ capProfile t ∧ capProfile t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem cap_zero {t : ℝ} (h : t ≤ 5 / 4) : capProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cap_one {t : ℝ} (h : 7 / 4 ≤ t) : capProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cap_support : tsupport capProfile ⊆ Ioi (1 : ℝ) := by
  have hC : tsupport capProfile ⊆ Ici (5 / 4 : ℝ) := by
    apply closure_minimal _ isClosed_Ici
    intro t ht
    by_contra h
    exact ht (cap_zero (le_of_lt (lt_of_not_ge h)))
  intro t ht
  have hbound : (5 / 4 : ℝ) ≤ t := hC ht
  show 1 < t
  linarith

private theorem cap_deriv_support : tsupport (deriv capProfile) ⊆ Icc (5 / 4 : ℝ) (7 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  apply ht
  by_cases hlo : t < 5 / 4
  · have he : capProfile =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlo] with s hs
      exact cap_zero (le_of_lt hs)
    exact he.deriv_eq.trans (deriv_const t _)
  · have hhi : 7 / 4 < t := lt_of_not_ge fun ht' => h ⟨le_of_not_gt hlo, ht'⟩
    have he : capProfile =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hhi] with s hs
      exact cap_one (le_of_lt hs)
    exact he.deriv_eq.trans (deriv_const t _)

private theorem cap_deriv_compact : HasCompactSupport (deriv capProfile) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) cap_deriv_support

private theorem cap_far_values {t : ℝ} (ht : 2 < t) :
    capProfile t = 1 ∧ deriv capProfile t = 0 ∧ deriv (deriv capProfile) t = 0 := by
  have hOut : t ∉ Icc (5 / 4 : ℝ) (7 / 4) := fun h => by linarith [h.2]
  exact ⟨cap_one (by linarith),
    image_eq_zero_of_notMem_tsupport (fun h => hOut (cap_deriv_support h)),
    image_eq_zero_of_notMem_tsupport (fun h => hOut (cap_deriv_support (tsupport_deriv_subset h)))⟩

private theorem far_zero {t : ℝ} (ht : t ≤ 2) :
    Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) = 0 := by
  simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero, Real.sin_zero]

run_cmd recordBoundary "CAP_SUPPORT_AND_FAR_VALUES"

private theorem bounded_time_multiplier {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) (φ : ℝ → ℝ) (C : ℝ) (hφ : Continuous φ)
    (hC : ∀ t, ‖φ t‖ ≤ C) :
    ∃ M : Lp V 2 μ →L[ℝ] Lp V 2 μ,
      ∀ f : Lp V 2 μ, (fun t => M f t) =ᵐ[μ] fun t => φ t • f t := by
  have hBound : MemLp φ ∞ μ :=
    memLp_top_of_bound hφ.aestronglyMeasurable C (.of_forall hC)
  let act (f : Lp V 2 μ) : ℝ → V := fun t => φ t • f t
  have hm (f : Lp V 2 μ) : MemLp (act f) 2 μ := hBound.smul (Lp.memLp f)
  let lift (f : Lp V 2 μ) := (hm f).toLp (act f)
  have hLift (f : Lp V 2 μ) : (fun t => lift f t) =ᵐ[μ] act f := (hm f).coeFn_toLp
  let A : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ :=
    { toFun := lift
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hLift (f+g), hLift f, hLift g, Lp.coeFn_add f g,
          Lp.coeFn_add (lift f) (lift g)] with t hfg hf hg hIn hOut
        change lift (f + g) t = (lift f + lift g) t
        change (f + g) t = f t + g t at hIn
        change (lift f + lift g) t = lift f t + lift g t at hOut
        rw [hfg, hOut, hf, hg]
        change φ t • (f + g) t = φ t • f t + φ t • g t
        rw [hIn, smul_add]
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [hLift (r • f), hLift f, Lp.coeFn_smul r f, Lp.coeFn_smul r (lift f)]
          with t hrf hf hIn hOut
        change lift (r • f) t = (r • lift f) t
        change (r • f) t = r • f t at hIn
        change (r • lift f) t = r • lift f t at hOut
        rw [hrf, hOut, hf]
        change φ t • (r • f) t = r • (φ t • f t)
        rw [hIn, smul_comm] }
  have hNorm (f : Lp V 2 μ) : ‖A f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hLift f] with t ht
    change ‖lift f t‖ ≤ C * ‖f t‖
    rw [ht]
    change ‖φ t • f t‖ ≤ C * ‖f t‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
  exact ⟨A.mkContinuous C hNorm, hLift⟩

private theorem indicator_eventuallyEq {V : Type*} [Zero V]
    (μ : Measure ℝ) (I : Set ℝ) (hI : MeasurableSet I) {f g : ℝ → V}
    (h : f =ᵐ[μ.restrict I] g) : I.indicator f =ᵐ[μ] I.indicator g := by
  have hOn : ∀ᵐ t ∂μ, t ∈ I → f t = g t := (ae_restrict_iff' hI).mp h
  filter_upwards [hOn] with t ht
  by_cases hti : t ∈ I
  · simp only [Set.indicator_of_mem hti, ht hti]
  · simp only [Set.indicator_of_notMem hti]

private theorem far_multiplier_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (μ : Measure ℝ) (a : ℝ → ℝ) (ha : ∀ t ≤ 2, a t = 0)
    (M : Lp V 2 μ →L[ℂ] Lp V 2 μ)
    (hM : ∀ f : Lp V 2 μ, (fun t => M f t) =ᵐ[μ] fun t => (a t : ℂ) • f t)
    {f g : Lp V 2 μ} {u v : ℝ → V}
    (hf : (fun t : ℝ => f t) =ᵐ[μ] u) (hg : (fun t : ℝ => g t) =ᵐ[μ] v)
    (h : ∀ t, 2 < t → u t = v t) : M f = M g := by
  apply Lp.ext
  filter_upwards [hM f, hM g, hf, hg] with t hMf hMg hft hgt
  change M f t = M g t
  rw [hMf, hMg, hft, hgt]
  by_cases ht : t ≤ 2
  · simp [ha t ht]
  · rw [h t (lt_of_not_ge ht)]

run_cmd recordBoundary "BOUNDED_L2_TIME_MULTIPLIERS_AND_FAR_LOCALITY"

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_end_input_and_output_enter_one_bounded_normal_graph_before_the_far_cutoff :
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
       let I := Ioi (1 : ℝ);
       let dtTail := dt.restrict I;
       let Tail := Lp V 2 dtTail;
       let cap := fun t : ℝ => Real.smoothTransition (2 * (t - 5 / 4));
       let far := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
       let Test := fun (ψ : ℝ → ℝ) => ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
       let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
         ((freq e j : ℂ)^2 - (κ : ℂ)^2) * (ψ t : ℂ) -
           ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
       ∀ (J : Tail →ₗᵢ[ℂ] L),
         (∀ a : Tail, (fun t : ℝ => J a t) =ᵐ[dt] I.indicator (fun t => a t)) →
       ∀ (Fout Ip : L →L[ℂ] L),
         (∀ f : L, (fun t : ℝ => Fout f t) =ᵐ[dt] fun t => (far t : ℂ) • f t) →
         B.comp Ip = ContinuousLinearMap.id ℂ L →
         (∀ a : ℝ × ℕ, normalSymbol δ freq e a ≠ 0) →
       letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
       ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X],
       ∀ (Read ReadTime Load : X →L[ℝ] Tail),
         (∀ (x : X) (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
           (∫ t : ℝ, b.repr (ReadTime x t) j * (ψ t : ℂ) ∂dtTail) =
             -(∫ t : ℝ, b.repr (Read x t) j * ((deriv ψ t : ℝ) : ℂ) ∂dtTail)) →
         (∀ (x : X) (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
           (∫ t : ℝ, b.repr (Load x t) j * (ψ t : ℂ) ∂dtTail) =
             (∫ t : ℝ, b.repr (Read x t) j * rhs j ψ t ∂dtTail)) →
       ∃ G : X →L[ℝ] L,
         (∀ x : X, (fun t : ℝ => T0 (G x) t) =ᵐ[dt]
           I.indicator (fun t => (cap t : ℂ) • Read x t)) ∧
         (∀ x : X, (fun t : ℝ => B (G x) t) =ᵐ[dt]
           I.indicator (fun t => (cap t : ℂ) • Load x t -
             (2 * deriv cap t : ℝ) • ReadTime x t -
             (deriv (deriv cap) t + 2 * κ * deriv cap t : ℝ) • Read x t)) ∧
         (∀ x : X, Fout (T0 (G x)) = Fout (J (Read x))) ∧
         (∀ x : X, Fout (B (G x)) = Fout (J (Load x))) := by
  intro V _ _ _ b freq e TB hTB hFreq hFinite dt L F q τ ang δ T0 Tt Ttt Tww B
    hT0 hTt hTtt hTww hB κ I dtTail Tail cap far Test rhs J hJ Fout Ip hFout hInv hSym
  let := NormedSpace.restrictScalars ℝ ℂ V
  intro X _ _ Read ReadTime Load hTime hLoad
  let two (t : ℝ) : ℝ := 2 * deriv cap t
  let comm (t : ℝ) : ℝ := deriv (deriv cap) t + 2 * κ * deriv cap t
  have hcap : ContDiff ℝ ∞ cap := cap_smooth
  have hcap₁ := (contDiff_infty_iff_deriv.mp hcap).2
  have hcap₂ := (contDiff_infty_iff_deriv.mp hcap₁).2
  have hTwo : Continuous two := continuous_const.mul hcap₁.continuous
  have hComm : Continuous comm := hcap₂.continuous.add (continuous_const.mul hcap₁.continuous)
  obtain ⟨C₁, hC₁⟩ := hTwo.bounded_above_of_compact_support
    (cap_deriv_compact.mul_left : HasCompactSupport two)
  obtain ⟨C₂, hC₂⟩ := hComm.bounded_above_of_compact_support
    (cap_deriv_compact.deriv.add cap_deriv_compact.mul_left : HasCompactSupport comm)
  obtain ⟨M₀, hM₀⟩ := bounded_time_multiplier (V := V) dtTail cap 1 hcap.continuous
    (fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (cap_range t).1]; exact (cap_range t).2)
  obtain ⟨M₁, hM₁⟩ := bounded_time_multiplier (V := V) dtTail two C₁ hTwo hC₁
  obtain ⟨M₂, hM₂⟩ := bounded_time_multiplier (V := V) dtTail comm C₂ hComm hC₂
  let W₀ := M₀.comp Load
  let W₁ := M₁.comp ReadTime
  let W₂ := M₂.comp Read
  let W : X →L[ℝ] Tail := W₀ - W₁ - W₂
  let Jr : Tail →L[ℝ] L := J.toContinuousLinearMap.restrictScalars ℝ
  let G : X →L[ℝ] L := (Ip.restrictScalars ℝ).comp (Jr.comp W)
  have hW (x : X) : (fun t : ℝ => W x t) =ᵐ[dtTail] fun t =>
      (cap t : ℂ) • Load x t - (2 * deriv cap t : ℝ) • ReadTime x t -
        (deriv (deriv cap) t + 2 * κ * deriv cap t : ℝ) • Read x t := by
    filter_upwards [Lp.coeFn_sub (W₀ x - W₁ x) (W₂ x), Lp.coeFn_sub (W₀ x) (W₁ x),
      hM₀ (Load x), hM₁ (ReadTime x), hM₂ (Read x)] with t hAll hFirst h₀ h₁ h₂
    change (W₀ x - W₁ x - W₂ x) t = _
    change (W₀ x - W₁ x - W₂ x) t = (W₀ x - W₁ x) t - W₂ x t at hAll
    change (W₀ x - W₁ x) t = W₀ x t - W₁ x t at hFirst
    change W₀ x t = (cap t : ℂ) • Load x t at h₀
    change W₁ x t = (2 * deriv cap t : ℝ) • ReadTime x t at h₁
    change W₂ x t = (deriv (deriv cap) t + 2 * κ * deriv cap t : ℝ) • Read x t at h₂
    rw [hAll, hFirst, h₀, h₁, h₂]
  have hGB (x : X) : B (G x) = J (W x) := DFunLike.congr_fun hInv (J (W x))
  have hBRead (x : X) : (fun t : ℝ => B (G x) t) =ᵐ[dt]
      I.indicator (fun t => (cap t : ℂ) • Load x t -
        (2 * deriv cap t : ℝ) • ReadTime x t -
        (deriv (deriv cap) t + 2 * κ * deriv cap t : ℝ) • Read x t) := by
    rw [hGB]
    exact (hJ (W x)).trans (indicator_eventuallyEq dt I measurableSet_Ioi (hW x))
  have hTRead (x : X) : (fun t : ℝ => T0 (G x) t) =ᵐ[dt]
      I.indicator (fun t => (cap t : ℂ) • Read x t) := by
    obtain ⟨U,Y,hU,hY,_,hFourier⟩ :=
      OriginalASDWeakEndCutoffHasItsExactFullCylinderFourierGraph.the_same_weak_end_cutoff_enters_the_literal_joint_Fourier_graph
        V b δ freq e (Read x) (ReadTime x) (Load x) (hTime x) (hLoad x)
        cap hcap cap_range cap_support cap_deriv_compact
    have hBY : B (G x) = Y := Lp.ext ((hBRead x).trans hY.symm)
    have hTU : T0 (G x) = U := by
      apply F.injective
      apply Lp.ext
      filter_upwards [hT0 (G x), hB (G x), hFourier] with a ht hb hUmode
      change F (T0 (G x)) a = (q a : ℂ)⁻¹ * F (G x) a at ht
      change F (B (G x)) a = (normalSymbol δ freq e a / (q a : ℂ)) * F (G x) a at hb
      change F Y a = normalSymbol δ freq e a * F U a at hUmode
      have hEq := hb.symm.trans ((congrArg (fun z : L => F z a) hBY).trans hUmode)
      rw [div_eq_mul_inv, mul_assoc] at hEq
      rw [ht]
      exact mul_left_cancel₀ (hSym a) hEq
    rw [hTU]
    exact hU
  run_tac liftM (recordBoundary "SAME_BOUNDED_GRAPH_EXACT_MODAL_VALUES")
  have hFar (t : ℝ) (ht : t ≤ 2) : far t = 0 := far_zero ht
  refine ⟨G, hTRead, hBRead, ?_, ?_⟩
  · intro x
    apply far_multiplier_eq dt far hFar Fout hFout (hTRead x) (hJ (Read x))
    intro t ht
    have htI : t ∈ I := by show 1 < t; linarith
    have hc : cap t = 1 := (cap_far_values ht).1
    simp only [Set.indicator_of_mem htI, hc, Complex.ofReal_one, one_smul]
  · intro x
    apply far_multiplier_eq dt far hFar Fout hFout (hBRead x) (hJ (Load x))
    intro t ht
    have htI : t ∈ I := by show 1 < t; linarith
    obtain ⟨hc, hd, hdd⟩ := cap_far_values ht
    change cap t = 1 at hc
    change deriv cap t = 0 at hd
    change deriv (deriv cap) t = 0 at hdd
    simp only [Set.indicator_of_mem htI, hc, hd, hdd, Complex.ofReal_one, one_smul,
      mul_zero, add_zero, zero_smul, sub_zero]
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph
