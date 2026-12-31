import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarEndHasItsActualModeEquationOnTheCore
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreSuppliesActualTimeJetEnvelopes

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarModesSatisfyTheirActualWeakEndEquations

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1092:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0694881a5856_B1092_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem jets_eq_on_positive {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f g : ℝ → C} {t : ℝ} (ht : 0 < t)
    (h : EqOn f g (Ioi 0)) :
    f t = g t ∧ deriv f t = deriv g t ∧ deriv (deriv f) t = deriv (deriv g) t := by
  have hGerm (s : ℝ) (hs : 0 < s) : f =ᶠ[𝓝 s] g :=
    Filter.mem_of_superset (Ioi_mem_nhds hs) fun _ hx => h hx
  have hFirst : deriv f =ᶠ[𝓝 t] deriv g :=
    Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs => (hGerm s hs).deriv_eq
  exact ⟨h ht, (hGerm t ht).deriv_eq, hFirst.deriv_eq⟩

private theorem two_color_reads_injective {α C V : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 μ × Lp C 2 μ))
    {x y : V}
    (h₁ : (fun p => (WithLp.ofLp (read x)).1 p) =ᵐ[μ] fun p => (WithLp.ofLp (read y)).1 p)
    (h₂ : (fun p => (WithLp.ofLp (read x)).2 p) =ᵐ[μ] fun p => (WithLp.ofLp (read y)).2 p) :
    x = y :=
  read.injective (WithLp.ofLp_injective 2 (Prod.ext (Lp.ext h₁) (Lp.ext h₂)))

private theorem encoded_color_reads {α C V : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 μ × Lp C 2 μ))
    {f g : α → C} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let x := read.symm (WithLp.toLp 2 (hf.toLp f,hg.toLp g))
    ((fun p => (WithLp.ofLp (read x)).1 p) =ᵐ[μ] f) ∧
    ((fun p => (WithLp.ofLp (read x)).2 p) =ᵐ[μ] g) := by
  dsimp only
  rw [LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
  exact ⟨hf.coeFn_toLp, hg.coeFn_toLp⟩

private theorem norm_of_dominated_color_reads {α C V : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 μ × Lp C 2 μ))
    (x : V) {m : α → ℝ} (hm : MemLp m 2 μ)
    (h : ∀ᵐ p ∂μ, ‖(WithLp.ofLp (read x)).1 p‖ ≤ m p ∧
      ‖(WithLp.ofLp (read x)).2 p‖ ≤ m p) :
    ‖x‖ ≤ 2 * ‖hm.toLp m‖ := by
  let z := WithLp.ofLp (read x)
  have hz₁ : ‖z.1‖ ≤ ‖hm.toLp m‖ :=
    Lp.norm_le_norm_of_ae_le (by
      filter_upwards [h, hm.coeFn_toLp] with p hp hmp
      exact hp.1.trans (hmp ▸ le_abs_self (m p)))
  have hz₂ : ‖z.2‖ ≤ ‖hm.toLp m‖ :=
    Lp.norm_le_norm_of_ae_le (by
      filter_upwards [h, hm.coeFn_toLp] with p hp hmp
      exact hp.2.trans (hmp ▸ le_abs_self (m p)))
  have hSplit : read x = WithLp.toLp 2 (z.1, (0 : Lp C 2 μ)) +
      WithLp.toLp 2 ((0 : Lp C 2 μ), z.2) := by
    apply WithLp.ofLp_injective 2
    change z = (z.1, 0) + (0, z.2)
    simp
  calc
    ‖x‖ = ‖read x‖ := (read.norm_map x).symm
    _ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [hSplit]
      simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
        norm_add_le (WithLp.toLp 2 (z.1, (0 : Lp C 2 μ))) (WithLp.toLp 2 ((0 : Lp C 2 μ), z.2))
    _ ≤ 2 * ‖hm.toLp m‖ := by linarith

private theorem integrable_with_supported_time_test {I : Set ℝ} {f g : ℝ → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hf : Measurable (I.indicator f))
    (hBound : ∀ t ∈ I, ‖f t‖ ≤ M)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ I) :
    Integrable (fun t => f t * g t) := by
  classical
  have hb : ∀ᵐ t : ℝ ∂volume, ‖I.indicator f t‖ ≤ M := ae_of_all _ fun t => by
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]; exact hBound t ht
    · rw [indicator_of_notMem ht, norm_zero]; exact hM
  have hi := (hg.integrable_of_hasCompactSupport hgc).bdd_mul hf.aestronglyMeasurable hb
  convert hi using 1
  funext t
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht]
  · have hz : g t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hgs h))
    simp [hz]

private theorem complex_test_support (f : ℝ → ℝ) :
    tsupport (fun t : ℝ => (f t : ℂ)) = tsupport f := by
  unfold tsupport Function.support
  congr 1
  ext t
  simp

private theorem compact_mode_time_tests {I : Set ℝ} (hI : IsOpen I)
    (u u₁ u₂ yU yW : ℝ → ℂ) (l k : ℂ)
    (hD : ∀ t ∈ I, HasDerivAt u (u₁ t) t ∧ HasDerivAt u₁ (u₂ t) t)
    (hMode : ∀ t ∈ I, yU t = l * u t - u₂ t ∧
      yW t = (l - k^2) * u t - u₂ t - (2*k) * u₁ t)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ t ∈ I,
      ‖u t‖ ≤ M ∧ ‖u₁ t‖ ≤ M ∧ ‖u₂ t‖ ≤ M)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ I) :
    let test := fun t : ℝ => (ψ t : ℂ)
    let test₁ := fun t : ℝ => ((deriv ψ t : ℝ) : ℂ)
    let test₂ := fun t : ℝ => ((deriv (deriv ψ) t : ℝ) : ℂ)
    let lhsU := fun t : ℝ => yU t * test t
    let lhsW := fun t : ℝ => yW t * test t
    let rhsU := fun t : ℝ => u t * (l * test t - test₂ t)
    let rhsW := fun t : ℝ => u t * ((l - k^2) * test t - test₂ t + (2*k) * test₁ t)
    Integrable lhsU ∧ Integrable lhsW ∧ Integrable rhsU ∧ Integrable rhsW ∧
      (∫ t : ℝ, lhsU t) = (∫ t : ℝ, rhsU t) ∧
      (∫ t : ℝ, lhsW t) = (∫ t : ℝ, rhsW t) := by
  classical
  intro test test₁ test₂ lhsU lhsW rhsU rhsW
  have hu : ContinuousOn u I := fun t ht => (hD t ht).1.continuousAt.continuousWithinAt
  have hm₀ : Measurable (I.indicator u) := by
    exact hu.measurable_piecewise continuousOn_const hI.measurableSet
  have hm₁ : Measurable (I.indicator u₁) := by
    convert (measurable_deriv u).indicator hI.measurableSet using 1
    exact indicator_congr (fun t ht => (hD t ht).1.deriv.symm)
  have hm₂ : Measurable (I.indicator u₂) := by
    convert (measurable_deriv u₁).indicator hI.measurableSet using 1
    exact indicator_congr (fun t ht => (hD t ht).2.deriv.symm)
  have hψAtTwo : ContDiff ℝ (1 + 1) ψ := by
    convert hψ using 1
    norm_num
  have hψ₁ : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψAtTwo).2.2
  have hCont₀ : Continuous test := Complex.ofRealCLM.continuous.comp hψ.continuous
  have hCont₁ : Continuous test₁ := Complex.ofRealCLM.continuous.comp hψ₁.continuous
  have hCont₂ : Continuous test₂ :=
    Complex.ofRealCLM.continuous.comp (hψ₁.continuous_deriv le_rfl)
  have hC₀ : HasCompactSupport test := by
    change IsCompact (tsupport (fun t : ℝ => (ψ t : ℂ)))
    rwa [complex_test_support]
  have hC₁ : HasCompactSupport test₁ := by
    change IsCompact (tsupport (fun t : ℝ => ((deriv ψ t : ℝ) : ℂ)))
    rw [complex_test_support]
    exact hψc.deriv
  have hC₂ : HasCompactSupport test₂ := by
    change IsCompact (tsupport (fun t : ℝ => ((deriv (deriv ψ) t : ℝ) : ℂ)))
    rw [complex_test_support]
    exact hψc.deriv.deriv
  have hS₀ : tsupport test ⊆ I := by
    change tsupport (fun t : ℝ => (ψ t : ℂ)) ⊆ I
    rwa [complex_test_support]
  have hS₁ : tsupport test₁ ⊆ I := by
    change tsupport (fun t : ℝ => ((deriv ψ t : ℝ) : ℂ)) ⊆ I
    rw [complex_test_support]
    exact tsupport_deriv_subset.trans hψs
  have hS₂ : tsupport test₂ ⊆ I := by
    change tsupport (fun t : ℝ => ((deriv (deriv ψ) t : ℝ) : ℂ)) ⊆ I
    rw [complex_test_support]
    exact tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hψs)
  have hT₀ (t : ℝ) : HasDerivAt test (test₁ t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hψ.differentiable (by norm_num) t).hasDerivAt)
  have hT₁ (t : ℝ) : HasDerivAt test₁ (test₂ t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hψ₁.differentiable one_ne_zero t).hasDerivAt)
  have h00 := integrable_with_supported_time_test hM hm₀ (fun t ht => (hBound t ht).1) hCont₀ hC₀ hS₀
  have h01 := integrable_with_supported_time_test hM hm₀ (fun t ht => (hBound t ht).1) hCont₁ hC₁ hS₁
  have h02 := integrable_with_supported_time_test hM hm₀ (fun t ht => (hBound t ht).1) hCont₂ hC₂ hS₂
  have h10 := integrable_with_supported_time_test hM hm₁ (fun t ht => (hBound t ht).2.1) hCont₀ hC₀ hS₀
  have h11 := integrable_with_supported_time_test hM hm₁ (fun t ht => (hBound t ht).2.1) hCont₁ hC₁ hS₁
  have h20 := integrable_with_supported_time_test hM hm₂ (fun t ht => (hBound t ht).2.2) hCont₀ hC₀ hS₀
  have hIBP₀₁ : (∫ t, u t * test₁ t) = -(∫ t, u₁ t * test t) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t ht => (hD t (hS₀ ht)).1) (fun t _ => hT₀ t) h01 h10 h00
  have hIBP₁₂ : (∫ t, u₁ t * test₁ t) = -(∫ t, u₂ t * test t) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t ht => (hD t (hS₀ ht)).2) (fun t _ => hT₀ t) h11 h20 h10
  have hIBP₀₂ : (∫ t, u t * test₂ t) = -(∫ t, u₁ t * test₁ t) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t ht => (hD t (hS₁ ht)).1) (fun t _ => hT₁ t) h02 h11 h01
  rw [hIBP₁₂, neg_neg] at hIBP₀₂
  have hL₀ : lhsU = fun t => l * (u t * test t) - u₂ t * test t := by
    funext t
    change yU t * test t = _
    by_cases ht : t ∈ I
    · rw [(hMode t ht).1]; ring
    · have hz : test t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hS₀ h))
      simp [hz]
  have hL₁ : lhsW = fun t => (l-k^2) * (u t * test t) - u₂ t * test t -
      (2*k) * (u₁ t * test t) := by
    funext t
    change yW t * test t = _
    by_cases ht : t ∈ I
    · rw [(hMode t ht).2]; ring
    · have hz : test t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hS₀ h))
      simp [hz]
  have hR₀ : rhsU = fun t => l * (u t * test t) - u t * test₂ t := by
    funext t
    change u t * (l * test t - test₂ t) = _
    ring
  have hR₁ : rhsW = fun t => (l-k^2) * (u t * test t) - u t * test₂ t +
      (2*k) * (u t * test₁ t) := by
    funext t
    change u t * ((l-k^2) * test t - test₂ t + (2*k) * test₁ t) = _
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL₀]; exact (h00.const_mul l).sub h20
  · rw [hL₁]; exact ((h00.const_mul (l-k^2)).sub h20).sub (h10.const_mul (2*k))
  · rw [hR₀]; exact (h00.const_mul l).sub h02
  · rw [hR₁]; exact ((h00.const_mul (l-k^2)).sub h02).add (h01.const_mul (2*k))
  · rw [hL₀, hR₀, integral_sub (h00.const_mul l) h20, integral_sub (h00.const_mul l) h02,
      hIBP₀₂]
  · have hSplitL : (∫ t, (l-k^2) * (u t * test t) - u₂ t * test t -
          (2*k) * (u₁ t * test t)) =
        (∫ t, (l-k^2) * (u t * test t) - u₂ t * test t) -
          (∫ t, (2*k) * (u₁ t * test t)) := by
      simpa only [Pi.sub_apply] using
        integral_sub ((h00.const_mul (l-k^2)).sub h20) (h10.const_mul (2*k))
    have hSplitR : (∫ t, (l-k^2) * (u t * test t) - u t * test₂ t +
          (2*k) * (u t * test₁ t)) =
        (∫ t, (l-k^2) * (u t * test t) - u t * test₂ t) +
          (∫ t, (2*k) * (u t * test₁ t)) := by
      simpa only [Pi.sub_apply] using
        integral_add ((h00.const_mul (l-k^2)).sub h02) (h01.const_mul (2*k))
    rw [hL₁, hR₁, hSplitL, hSplitR, integral_sub (h00.const_mul (l-k^2)) h20,
      integral_sub (h00.const_mul (l-k^2)) h02,
      integral_const_mul (2*k) (fun t => u₁ t * test t),
      integral_const_mul (2*k) (fun t => u t * test₁ t), hIBP₀₂, hIBP₀₁]
    ring

run_cmd recordBoundary "TIME_TESTS_AND_EXACT_COLOR_READBACKS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_actual_compact_scalar_modes_satisfy_both_weak_end_equations :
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
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  S.GeometryConditions → S.BoundaryIsFlat → S.EndWeightConditions (fun e : Bool => e = false) →
  letI : MeasurableSpace P := borel P;
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e z (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Measurable (readTime e)) →
  ∀ (e : Bool),
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let _d := nativeSmoothD0 cov hcov;
    let _div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let μ := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μ;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ (f : EndR), (fun p => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) →
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
      ∀ (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR))
        (TB : V →ₗ.[ℂ] V) (eb : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ),
        (∀ x : V, (let c := WithLp.ofLp (readScalar x);
          readScalar ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-c.2,c.1))) →
        let squared := fun (x y : EndR) =>
          ∃ h : EndH, (ι x,h) ∈ H.graph ∧ (h,ι y) ∈ H.graph;
        (∀ x y : V, (x,y) ∈ TB.graph ↔
          squared (WithLp.ofLp (readScalar x)).1 (WithLp.ofLp (readScalar y)).1 ∧
          squared (WithLp.ofLp (readScalar x)).2 (WithLp.ofLp (readScalar y)).2) →
        (∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph) →
        let Tensor := ASDAdjoint.CovariantTensor E 0;
        let timeCurve := fun (y : B) (s : ℝ) =>
          (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
        let coeff := fun (T : Tensor) (y : B) (s : ℝ) => (idColor
          (originalModelAdjointCoefficientRetraction
            ((originalActualAdjointEndSection E e (fun p => T p 0) (timeCurve y s)).restrictScalars ℝ)) : C);
        let f₀ := fun (T : Tensor) (t : ℝ) (y : B) => coeff T y t;
        let f₁ := fun (T : Tensor) (t : ℝ) (y : B) => deriv (coeff T y) t;
        let f₂ := fun (T : Tensor) (t : ℝ) (y : B) => deriv (deriv (coeff T y)) t;
        ∀ (F G₀ : Tensor),
          CovariantSobolev.SmoothTensor ad F → CovariantSobolev.SmoothTensor ad G₀ →
          (∀ T ∈ ({F,G₀} : Set Tensor),
            IsCompact (closure {q : P | T q 0 ≠ 0}) ∧
            closure {q : P | T q 0 ≠ 0} ⊆ region e) →
          ∀ (a b : ℝ), 1 < a → a < b →
          let I := Set.Ioo a b;
          ∃ x₀ x₁ x₂ yU yW : ℝ → V,
            (∀ t ∈ I,
              let z₀ := WithLp.ofLp (readScalar (x₀ t));
              let z₁ := WithLp.ofLp (readScalar (x₁ t));
              let z₂ := WithLp.ofLp (readScalar (x₂ t));
              let zU := WithLp.ofLp (readScalar (yU t));
              let zW := WithLp.ofLp (readScalar (yW t));
              ∃ (hp : ∀ y : B, off e (timeCurve y t)),
                let q := fun y : B => ASDGeometry.endPoint G e (timeCurve y t) (hp y);
                let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
                  (idColor (originalActualAdjointEndCoefficient E e p x) : C);
                let plain := fun (T : Tensor) (y : B) => read (q y) (Δ T (q y) 0);
                let weighted := fun (T : Tensor) (y : B) =>
                  read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0);
                ((fun y : B => z₀.1 y) =ᵐ[μ] f₀ F t) ∧
                ((fun y : B => z₀.2 y) =ᵐ[μ] f₀ G₀ t) ∧
                ((fun y : B => z₁.1 y) =ᵐ[μ] f₁ F t) ∧
                ((fun y : B => z₁.2 y) =ᵐ[μ] f₁ G₀ t) ∧
                ((fun y : B => z₂.1 y) =ᵐ[μ] f₂ F t) ∧
                ((fun y : B => z₂.2 y) =ᵐ[μ] f₂ G₀ t) ∧
                ((fun y : B => zU.1 y) =ᵐ[μ] plain F) ∧
                ((fun y : B => zU.2 y) =ᵐ[μ] plain G₀) ∧
                ((fun y : B => zW.1 y) =ᵐ[μ] weighted F) ∧
                ((fun y : B => zW.2 y) =ᵐ[μ] weighted G₀)) ∧
            (∀ t ∈ I, HasDerivAt x₀ (x₁ t) t ∧ HasDerivAt x₁ (x₂ t) t) ∧
            ∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
              let u := fun t : ℝ => (eb.repr (x₀ t)) j;
              let test := fun t : ℝ => (ψ t : ℂ);
              let test₁ := fun t : ℝ => ((deriv ψ t : ℝ) : ℂ);
              let test₂ := fun t : ℝ => ((deriv (deriv ψ) t : ℝ) : ℂ);
              let lhsU := fun t : ℝ => (eb.repr (yU t)) j * test t;
              let lhsW := fun t : ℝ => (eb.repr (yW t)) j * test t;
              let rhsU := fun t : ℝ =>
                u t * ((freq j : ℂ)^2 * test t - test₂ t);
              let rhsW := fun t : ℝ => u t *
                (((freq j : ℂ)^2 - (κ e : ℂ)^2) * test t - test₂ t + (2 * (κ e : ℂ)) * test₁ t);
              Integrable lhsU ∧ Integrable lhsW ∧ Integrable rhsU ∧ Integrable rhsW ∧
              (∫ t : ℝ, lhsU t) = (∫ t : ℝ, rhsU t) ∧
              (∫ t : ℝ, lhsW t) = (∫ t : ℝ, rhsW t)

:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hFlat hWeight
    region readTime hOpen hRegion hTime hTimeM e hν z₀ tm ht Kb B A hA hreg cov hcov d div μ
    EndR EndH H ι hι V vNorm vInner vComplete readScalar TB eb freq hI squared hGraph hBasis
    Tensor timeCurve coeff f₀ f₁ f₂ F G₀ hF hG hSupport a b ha hab I
  classical
  run_tac liftM (recordBoundary "ORIGINAL_INPUTS")
  have hFmem : F ∈ ({F,G₀} : Set Tensor) := Set.mem_insert _ _
  have hGmem : G₀ ∈ ({F,G₀} : Set Tensor) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hInside (t : ℝ) (ht : t ∈ I) : 1 < t := ha.trans ht.1
  obtain ⟨_, L, hL, hSlices, hEnvelope⟩ :=
    OriginalASDCompactEndCoreSuppliesActualTimeJetEnvelopes.same_actual_compact_end_core_has_a_common_time_jet_envelope
      S hGeom region readTime hOpen hRegion hTime hTimeM e tm F G₀ hF hG hSupport
  run_tac liftM (recordBoundary "SAME_ACTUAL_COMPACT_TIME_JET_ENVELOPE")
  have hMeas (t : ℝ) (ht : t ∈ I) (T : Tensor) (hT : T ∈ ({F,G₀} : Set Tensor)) :
      AEStronglyMeasurable (f₀ T t) μ ∧ AEStronglyMeasurable (f₁ T t) μ ∧
        AEStronglyMeasurable (f₂ T t) μ :=
    (hSlices t (hInside t ht) T hT).2.2.2
  obtain ⟨m,hm,hBound⟩ := hEnvelope a b ha hab
  have hEnvelopeI : ∃ m : B → ℝ, MemLp m 2 μ ∧ ∀ᵐ y ∂μ, ∀ t ∈ I,
      ∀ T ∈ ({F,G₀} : Set Tensor),
        ‖f₀ T t y‖ ≤ m y ∧ ‖f₁ T t y‖ ≤ m y ∧ ‖f₂ T t y‖ ≤ m y :=
    ⟨m,hm,hBound⟩
  obtain ⟨x₀,x₁,x₂,hReads,hStrong,hModeD⟩ :=
    OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2.same_original_color_time_jets_are_strong_l2_and_mode_derivatives
      S hGeom hWeight e (region e) (hOpen e) (hRegion e) a b ha.le hab tm F G₀ hF hG
      hMeas hEnvelopeI V readScalar eb
  run_tac liftM (recordBoundary "SAME_ACTUAL_STRONG_TIME_JETS")
  have hLp (t : ℝ) (ht : t ∈ I) (T : Tensor) (hT : T ∈ ({F,G₀} : Set Tensor)) :
      MemLp (f₀ T t) 2 μ ∧ MemLp (f₁ T t) 2 μ ∧ MemLp (f₂ T t) 2 μ := by
    obtain ⟨h₀,h₁,h₂⟩ := hMeas t ht T hT
    refine ⟨hm.of_le h₀ ?_, hm.of_le h₁ ?_, hm.of_le h₂ ?_⟩
    · exact hBound.mono fun y hy => (hy t ht T hT).1.trans (le_abs_self (m y))
    · exact hBound.mono fun y hy => (hy t ht T hT).2.1.trans (le_abs_self (m y))
    · exact hBound.mono fun y hy => (hy t ht T hT).2.2.trans (le_abs_self (m y))
  let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
    (idColor (originalActualAdjointEndCoefficient E e p x) : C)
  let dataSpec (t : ℝ) (yU yW : V) : Prop :=
    let zU := WithLp.ofLp (readScalar yU)
    let zW := WithLp.ofLp (readScalar yW)
    (∃ hp : ∀ y : B, off e (timeCurve y t),
      let q := fun y : B => ASDGeometry.endPoint G e (timeCurve y t) (hp y)
      let plain := fun (T : Tensor) (y : B) => read (q y) (Δ T (q y) 0)
      let weighted := fun (T : Tensor) (y : B) =>
        read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0)
      ((fun y : B => zU.1 y) =ᵐ[μ] plain F) ∧
      ((fun y : B => zU.2 y) =ᵐ[μ] plain G₀) ∧
      ((fun y : B => zW.1 y) =ᵐ[μ] weighted F) ∧
      ((fun y : B => zW.2 y) =ᵐ[μ] weighted G₀)) ∧
    ∀ j : ℕ, (eb.repr yU) j =
        (freq j : ℂ)^2 * (eb.repr (x₀ t)) j - (eb.repr (x₂ t)) j ∧
      (eb.repr yW) j = ((freq j : ℂ)^2 - (κ e : ℂ)^2) * (eb.repr (x₀ t)) j
        - (eb.repr (x₂ t)) j - (2 * (κ e : ℂ)) * (eb.repr (x₁ t)) j
  have hData (t : ℝ) (ht : t ∈ I) : ∃ yU yW : V, dataSpec t yU yW := by
    have ht0 : 0 < t := zero_lt_one.trans (hInside t ht)
    let tt : Completion.PositiveTime := ⟨t, ht0⟩
    let curveAt := fun (y : B) (s : ℝ) =>
      (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tt)
    let coeffAt := fun (T : Tensor) (y : B) (s : ℝ) => (idColor
      (originalModelAdjointCoefficientRetraction
        ((originalActualAdjointEndSection E e (fun p => T p 0) (curveAt y s)).restrictScalars ℝ)) : C)
    let valueAt := fun (T : Tensor) (y : B) => coeffAt T y tt.val
    let time₁At := fun (T : Tensor) (y : B) => deriv (coeffAt T y) tt.val
    let time₂At := fun (T : Tensor) (y : B) => deriv (deriv (coeffAt T y)) tt.val
    have hCurve (y : B) : timeCurve y t = (y.val, tt) := by
      change (y.val, if hs : 0 < t then (⟨t,hs⟩ : Completion.PositiveTime) else tm) = _
      rw [dite_eq_left ht0]
    have hGerm (T : Tensor) (y : B) : EqOn (coeffAt T y) (coeff T y) (Ioi 0) := by
      intro s hs
      have hs0 : 0 < s := hs
      have hSame : curveAt y s = timeCurve y s := by
        change (y.val, if hs' : 0 < s then (⟨s,hs'⟩ : Completion.PositiveTime) else tt) =
          (y.val, if hs' : 0 < s then (⟨s,hs'⟩ : Completion.PositiveTime) else tm)
        rw [dite_eq_left hs0, dite_eq_left hs0]
      change (idColor (originalModelAdjointCoefficientRetraction
        ((originalActualAdjointEndSection E e (fun p => T p 0) (curveAt y s)).restrictScalars ℝ)) : C)
        = idColor (originalModelAdjointCoefficientRetraction
        ((originalActualAdjointEndSection E e (fun p => T p 0) (timeCurve y s)).restrictScalars ℝ))
      rw [hSame]
    have hValue (T : Tensor) : valueAt T = f₀ T t :=
      funext fun y => (jets_eq_on_positive ht0 (hGerm T y)).1
    have hFirst (T : Tensor) : time₁At T = f₁ T t :=
      funext fun y => (jets_eq_on_positive ht0 (hGerm T y)).2.1
    have hSecond (T : Tensor) : time₂At T = f₂ T t :=
      funext fun y => (jets_eq_on_positive ht0 (hGerm T y)).2.2
    have hCompact (T : Tensor) (hT : T ∈ ({F,G₀} : Set Tensor)) :
        HasCompactSupport (valueAt T) := by
      rw [hValue T]
      exact hL.of_isClosed_subset isClosed_closure (hSlices t (hInside t ht) T hT).1
    have h0F : MemLp (valueAt F) 2 μ := hValue F ▸ (hLp t ht F hFmem).1
    have h0G : MemLp (valueAt G₀) 2 μ := hValue G₀ ▸ (hLp t ht G₀ hGmem).1
    have h1F : MemLp (time₁At F) 2 μ := hFirst F ▸ (hLp t ht F hFmem).2.1
    have h1G : MemLp (time₁At G₀) 2 μ := hFirst G₀ ▸ (hLp t ht G₀ hGmem).2.1
    have h2F : MemLp (time₂At F) 2 μ := hSecond F ▸ (hLp t ht F hFmem).2.2
    have h2G : MemLp (time₂At G₀) 2 μ := hSecond G₀ ▸ (hLp t ht G₀ hGmem).2.2
    obtain ⟨hp, f, g₀, hAt⟩ :=
      OriginalASDWeightedScalarEndHasItsActualModeEquationOnTheCore.same_original_end_laplacian_has_weighted_and_unweighted_actual_mode_equations
        S hGeom hFlat hWeight e (region e) (hOpen e) (hRegion e) hν z₀ tt (hInside t ht)
        ι hι V readScalar TB eb freq hI hGraph hBasis F G₀ hF hG
        (hCompact F hFmem) (hCompact G₀ hGmem) h1F h1G h2F h2G
    let qAt := fun y : B => ASDGeometry.endPoint G e (y.val,tt) (hp y)
    let plainAt := fun (T : Tensor) (y : B) => read (qAt y) (Δ T (qAt y) 0)
    let weightedAt := fun (T : Tensor) (y : B) =>
      read (qAt y) ((φ (qAt y))⁻¹ • Δ (fun p : P => φ p • T p) (qAt y) 0)
    obtain ⟨hsF,hsG,huF,huG,hwF,hwG,hAtResult⟩ := hAt.2 h0F h0G
    have huF' : MemLp (plainAt F) 2 μ := huF
    have huG' : MemLp (plainAt G₀) 2 μ := huG
    have hwF' : MemLp (weightedAt F) 2 μ := hwF
    have hwG' : MemLp (weightedAt G₀) 2 μ := hwG
    let encode : EndR → EndR → V := fun x y => readScalar.symm (WithLp.toLp 2 (x,y))
    let X₀ := encode (h0F.toLp (valueAt F)) (h0G.toLp (valueAt G₀))
    let X₁ := encode (h1F.toLp (time₁At F)) (h1G.toLp (time₁At G₀))
    let X₂ := encode (h2F.toLp (time₂At F)) (h2G.toLp (time₂At G₀))
    let YU := encode (huF'.toLp (plainAt F)) (huG'.toLp (plainAt G₀))
    let YW := encode (hwF'.toLp (weightedAt F)) (hwG'.toLp (weightedAt G₀))
    obtain ⟨r₀F,r₀G,r₁F,r₁G,r₂F,r₂G⟩ := hReads t ht
    obtain ⟨R₀F,R₀G⟩ := encoded_color_reads readScalar h0F h0G
    obtain ⟨R₁F,R₁G⟩ := encoded_color_reads readScalar h1F h1G
    obtain ⟨R₂F,R₂G⟩ := encoded_color_reads readScalar h2F h2G
    have hX₀ : X₀ = x₀ t := two_color_reads_injective readScalar
       (R₀F.trans ((Filter.EventuallyEq.of_eq (hValue F)).trans r₀F.symm)) (R₀G.trans ((Filter.EventuallyEq.of_eq (hValue G₀)).trans r₀G.symm))
    have hX₁ : X₁ = x₁ t := two_color_reads_injective readScalar
       (R₁F.trans ((Filter.EventuallyEq.of_eq (hFirst F)).trans r₁F.symm)) (R₁G.trans ((Filter.EventuallyEq.of_eq (hFirst G₀)).trans r₁G.symm))
    have hX₂ : X₂ = x₂ t := two_color_reads_injective readScalar
       (R₂F.trans ((Filter.EventuallyEq.of_eq (hSecond F)).trans r₂F.symm)) (R₂G.trans ((Filter.EventuallyEq.of_eq (hSecond G₀)).trans r₂G.symm))
    have hp' (y : B) : off e (timeCurve y t) := hCurve y ▸ hp y
    have hPoint (y : B) : ASDGeometry.endPoint G e (timeCurve y t) (hp' y) = qAt y := by
      have hEqual (z z' : cyl) (h : z = z') (hz : off e z) (hz' : off e z') :
          ASDGeometry.endPoint G e z hz = ASDGeometry.endPoint G e z' hz' := by
        subst z'
        rfl
      exact hEqual _ _ (hCurve y) (hp' y) (hp y)
    refine ⟨YU,YW,⟨hp', ?_⟩, ?_⟩
    · obtain ⟨hUF,hUG⟩ := encoded_color_reads readScalar huF' huG'
      obtain ⟨hWF,hWG⟩ := encoded_color_reads readScalar hwF' hwG'
      refine ⟨hUF.trans ?_, hUG.trans ?_, hWF.trans ?_, hWG.trans ?_⟩ <;>
        apply ae_of_all <;> intro y
      · exact congrArg (fun p : P => read p (Δ F p 0)) (hPoint y).symm
      · exact congrArg (fun p : P => read p (Δ G₀ p 0)) (hPoint y).symm
      · exact congrArg (fun p : P =>
          read p ((φ p)⁻¹ • Δ (fun q : P => φ q • F q) p 0)) (hPoint y).symm
      · exact congrArg (fun p : P =>
          read p ((φ p)⁻¹ • Δ (fun q : P => φ q • G₀ q) p 0)) (hPoint y).symm
    · have hMode : ∀ j : ℕ, (eb.repr YU) j = (freq j : ℂ)^2 * (eb.repr X₀) j -
          (eb.repr X₂) j ∧ (eb.repr YW) j = ((freq j : ℂ)^2 - (κ e : ℂ)^2) *
            (eb.repr X₀) j - (eb.repr X₂) j - (2 * (κ e : ℂ)) * (eb.repr X₁) j :=
        hAtResult.2.2.2
      simpa only [hX₀, hX₁, hX₂] using hMode
  run_tac liftM (recordBoundary "ORIGINAL_GRAPH_MODAL_IDENTITIES_ON_THE_SAME_SLICES")
  let yU : ℝ → V := fun t => if ht : t ∈ I then (hData t ht).choose else 0
  let yW : ℝ → V := fun t => if ht : t ∈ I then (hData t ht).choose_spec.choose else 0
  have hResult (t : ℝ) (ht : t ∈ I) : dataSpec t (yU t) (yW t) := by
    simpa only [yU, yW, dite_eq_left ht] using (hData t ht).choose_spec.choose_spec
  have hNorm (t : ℝ) (ht : t ∈ I) :
      ‖x₀ t‖ ≤ 2 * ‖hm.toLp m‖ ∧ ‖x₁ t‖ ≤ 2 * ‖hm.toLp m‖ ∧ ‖x₂ t‖ ≤ 2 * ‖hm.toLp m‖ := by
    obtain ⟨r₀F,r₀G,r₁F,r₁G,r₂F,r₂G⟩ := hReads t ht
    refine ⟨norm_of_dominated_color_reads readScalar (x₀ t) hm ?_,
      norm_of_dominated_color_reads readScalar (x₁ t) hm ?_,
      norm_of_dominated_color_reads readScalar (x₂ t) hm ?_⟩
    · filter_upwards [r₀F, r₀G, hBound] with y hF' hG' hy
      exact ⟨hF'.symm ▸ (hy t ht F hFmem).1, hG'.symm ▸ (hy t ht G₀ hGmem).1⟩
    · filter_upwards [r₁F, r₁G, hBound] with y hF' hG' hy
      exact ⟨hF'.symm ▸ (hy t ht F hFmem).2.1, hG'.symm ▸ (hy t ht G₀ hGmem).2.1⟩
    · filter_upwards [r₂F, r₂G, hBound] with y hF' hG' hy
      exact ⟨hF'.symm ▸ (hy t ht F hFmem).2.2, hG'.symm ▸ (hy t ht G₀ hGmem).2.2⟩
  have hModeNorm (j : ℕ) (x : V) : ‖(eb.repr x) j‖ ≤ ‖x‖ := by
    rw [← eb.repr.norm_map x]
    exact lp.norm_apply_le_norm (by norm_num) (eb.repr x) j
  refine ⟨x₀,x₁,x₂,yU,yW,?_,hStrong,?_⟩
  · intro t ht
    obtain ⟨hp,hUF,hUG,hWF,hWG⟩ := (hResult t ht).1
    obtain ⟨r₀F,r₀G,r₁F,r₁G,r₂F,r₂G⟩ := hReads t ht
    exact ⟨hp,r₀F,r₀G,r₁F,r₁G,r₂F,r₂G,hUF,hUG,hWF,hWG⟩
  · intro j ψ hψ hψc hψs
    exact compact_mode_time_tests (I := I) isOpen_Ioo
      (fun t => (eb.repr (x₀ t)) j) (fun t => (eb.repr (x₁ t)) j) (fun t => (eb.repr (x₂ t)) j)
      (fun t => (eb.repr (yU t)) j) (fun t => (eb.repr (yW t)) j)
      ((freq j : ℂ)^2) (κ e : ℂ) (hModeD j) (fun t ht => (hResult t ht).2 j)
      (mul_nonneg (by norm_num) (norm_nonneg _)) (fun t ht =>
        ⟨(hModeNorm j _).trans (hNorm t ht).1,
         (hModeNorm j _).trans (hNorm t ht).2.1,
         (hModeNorm j _).trans (hNorm t ht).2.2⟩) ψ hψ hψc hψs

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarModesSatisfyTheirActualWeakEndEquations

-- The literal contract audit retains the unused common chart aliases d and div.
set_option linter.unusedVariables false
