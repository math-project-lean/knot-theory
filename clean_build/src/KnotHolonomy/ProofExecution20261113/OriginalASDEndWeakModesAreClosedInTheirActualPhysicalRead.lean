import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarComplexificationHasTheActualFourierInput

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndWeakModesAreClosedInTheirActualPhysicalRead

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1098:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8fca93616adc_B1098_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def conjugateLp (μ : Measure ℝ) : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ

private theorem conjugateLp_bound (μ : Measure ℝ) (z : Lp ℂ 2 μ) :
    ‖conjugateLp μ z‖ ≤ ‖z‖ := by
  let C := Complex.conjLIE.toLinearIsometry.toContinuousLinearMap
  change ‖C.compLp z‖ ≤ ‖z‖
  calc
    _ ≤ ‖C‖ * ‖z‖ := C.norm_compLp_le z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right
      Complex.conjLIE.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
    _ = _ := one_mul _

private def againstTimeTest (μ : Measure ℝ) (η : ℝ → ℂ) :
    Lp ℂ 2 μ →L[ℝ] ℂ := by
  classical
  exact if hη : MemLp η 2 μ then
    (innerSL ℂ (conjugateLp μ (hη.toLp η))).restrictScalars ℝ
  else 0

private theorem againstTimeTest_spec {μ : Measure ℝ} {η : ℝ → ℂ} (hη : MemLp η 2 μ) :
    ‖againstTimeTest μ η‖ ≤ (eLpNorm η 2 μ).toReal ∧
    ∀ f : Lp ℂ 2 μ, Integrable (fun t => f t * η t) μ ∧
      againstTimeTest μ η f = ∫ t : ℝ, f t * η t ∂μ := by
  let c := conjugateLp μ (hη.toLp η)
  have hC : (fun t => c t) =ᵐ[μ] fun t => (starRingEnd ℂ) (η t) := by
    refine (Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
      (hη.toLp η)).trans ?_
    exact hη.coeFn_toLp.mono fun t ht => congrArg (starRingEnd ℂ) ht
  have hSame (f : Lp ℂ 2 μ) :
      (fun t => inner ℂ (c t) (f t)) =ᵐ[μ] fun t => f t * η t := by
    filter_upwards [hC] with t ht
    rw [show c t = (starRingEnd ℂ) (η t) from ht, RCLike.inner_apply, RCLike.conj_conj]
  have hPair : againstTimeTest μ η = (innerSL ℂ c).restrictScalars ℝ := by
    simp only [againstTimeTest, dite_eq_left hη, c]
  refine ⟨?_, fun f => ⟨?_, ?_⟩⟩
  · rw [hPair, ContinuousLinearMap.norm_restrictScalars, innerSL_apply_norm, ← Lp.norm_toLp η hη]
    exact conjugateLp_bound μ _
  · exact (L2.integrable_inner (𝕜 := ℂ) c f).congr (hSame f)
  · rw [hPair]
    change innerSL ℂ c f = _
    rw [innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae (hSame f)

private theorem complexify_compact_time_test {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {f : ℝ → ℝ} (hCont : Continuous f) (hCompact : HasCompactSupport f) :
    MemLp (fun t : ℝ => (f t : ℂ)) 2 μ := by
  apply (Complex.ofRealCLM.continuous.comp hCont).memLp_of_hasCompactSupport
  change IsCompact (tsupport (fun t : ℝ => (f t : ℂ)))
  have hSupp : Function.support (fun t : ℝ => (f t : ℂ)) = Function.support f := by
    ext t
    simp [Function.mem_support]
  rw [tsupport, hSupp]
  exact hCompact

private theorem actual_drift_time_tests_memLp {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (l k : ℂ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hC : HasCompactSupport ψ) :
    MemLp (fun t : ℝ => (ψ t : ℂ)) 2 μ ∧
    MemLp (fun t : ℝ => (l - k^2) * (ψ t : ℂ) -
      ((deriv (deriv ψ) t : ℝ) : ℂ) + (2*k) * ((deriv ψ t : ℝ) : ℂ)) 2 μ := by
  have hψAtTwo : ContDiff ℝ (1 + 1) ψ := by
    convert hψ using 1
    norm_num
  have hψ₁ : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψAtTwo).2.2
  have h₀ := complexify_compact_time_test (μ := μ) hψ.continuous hC
  have h₁ := complexify_compact_time_test (μ := μ) hψ₁.continuous hC.deriv
  have h₂ := complexify_compact_time_test (μ := μ) (hψ₁.continuous_deriv le_rfl) hC.deriv.deriv
  exact ⟨h₀, ((h₀.const_mul (l - k^2)).sub h₂).add (h₁.const_mul (2*k))⟩

run_cmd recordBoundary "ACTUAL_COMPLEX_L2_TEST_PAIRINGS"

set_option linter.unusedTactic false in
theorem same_original_physical_end_modes_define_a_closed_weak_normal_graph :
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
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
          (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
          (∀ e (a : Input e),
            U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
          (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
            timeSet.indicator (fun t => g t)) ∧
          let mode := fun (e : Bool) (j : ℕ) (a : Input e) (t : ℝ) =>
            (eb.repr (zeroExtend (U e a) t)) j;
          ∃ pair : ∀ (e : Bool), ℕ → (ℝ → ℂ) → Input e →L[ℝ] ℂ,
            (∀ (e : Bool) (j : ℕ) (η : ℝ → ℂ), MemLp η 2 dt →
              ‖pair e j η‖ ≤ (eLpNorm η 2 dt).toReal ∧
              ∀ a : Input e, Integrable (fun t => mode e j a t * η t) dt ∧
                pair e j η a = ∫ t : ℝ, mode e j a t * η t ∂dt) ∧
            ∀ (e weighted : Bool),
              let κ : ℝ := if weighted && !e then -S.delta false else 0;
              let Test := fun ψ : ℝ → ℝ =>
                ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ timeSet;
              let asC := fun (ψ : ℝ → ℝ) (t : ℝ) => (ψ t : ℂ);
              let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
                ((freq e j : ℂ)^2 - (κ : ℂ)^2) * asC ψ t -
                  ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
              ∃ W : Submodule ℝ (Input e × Input e),
                (W : Set (Input e × Input e)) =
                  {a | ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                    (∫ t : ℝ, mode e j a.2 t * asC ψ t ∂dt) =
                      (∫ t : ℝ, mode e j a.1 t * rhs j ψ t ∂dt)} ∧
                IsClosed (W : Set (Input e × Input e)) ∧ CompleteSpace W ∧
                (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                  MemLp (asC ψ) 2 dt ∧ MemLp (rhs j ψ) 2 dt ∧
                  ∀ a : Input e × Input e,
                    Integrable (fun t => mode e j a.2 t * asC ψ t) dt ∧
                    Integrable (fun t => mode e j a.1 t * rhs j ψ t) dt) ∧
                ∀ (aN : ℕ → Input e × Input e) (a : Input e × Input e),
                  Tendsto aN atTop (𝓝 a) → (∀ n, aN n ∈ W) → a ∈ W

:= by
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR
    dt dtTail hS region readTime hOpen hRegion hTime physVol Input V vNorm vInner vComplete
    readScalar hI eb freq
  let : MeasurableSpace P := borel P
  obtain ⟨cyl,hPoint,hRead,hMeasure,U,zeroExtend,hComplex,hReadValue,hZero⟩ :=
    OriginalASDEndScalarComplexificationHasTheActualFourierInput.same_original_physical_end_colors_supply_the_exact_complex_time_l2_input
      S hS region readTime hOpen hRegion hTime V readScalar hI
  run_tac liftM (recordBoundary "SAME_ACTUAL_PHYSICAL_FOURIER_INPUT")
  refine ⟨cyl,hPoint,hRead,hMeasure,U,zeroExtend,hComplex,hReadValue,hZero,?_⟩
  intro mode
  let modeVec (j : ℕ) : V →L[ℝ] ℂ :=
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
      eb.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have hModeVec (j : ℕ) : ‖modeVec j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(eb.repr x) j‖ ≤ 1 * ‖x‖
    rw [one_mul, ← eb.repr.norm_map x]
    exact lp.norm_apply_le_norm (by norm_num) (eb.repr x) j
  let toTime (e : Bool) : Input e →L[ℝ] Lp V 2 dt :=
    (zeroExtend.toContinuousLinearMap.restrictScalars ℝ).comp
      (U e).toContinuousLinearEquiv.toContinuousLinearMap
  have hTimeNorm (e : Bool) (x : Input e) : ‖toTime e x‖ = ‖x‖ :=
    (zeroExtend.norm_map (U e x)).trans ((U e).norm_map x)
  let toMode (e : Bool) (j : ℕ) : Input e →L[ℝ] Lp ℂ 2 dt :=
    ((modeVec j).compLpL 2 dt).comp (toTime e)
  have hModeNorm (e : Bool) (j : ℕ) : ‖toMode e j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(modeVec j).compLp (toTime e x)‖ ≤ 1 * ‖x‖
    exact ((modeVec j).norm_compLp_le (toTime e x)).trans
      (by rw [← hTimeNorm e x]; exact mul_le_mul_of_nonneg_right (hModeVec j) (norm_nonneg _))
  have hModeRead (e : Bool) (j : ℕ) (x : Input e) :
      (fun t => toMode e j x t) =ᵐ[dt] mode e j x :=
    (modeVec j).coeFn_compLpL (toTime e x)
  let pair (e : Bool) (j : ℕ) (η : ℝ → ℂ) : Input e →L[ℝ] ℂ :=
    (againstTimeTest dt η).comp (toMode e j)
  have hPair (e : Bool) (j : ℕ) (η : ℝ → ℂ) (hη : MemLp η 2 dt) :
      ‖pair e j η‖ ≤ (eLpNorm η 2 dt).toReal ∧
      ∀ a : Input e, Integrable (fun t => mode e j a t * η t) dt ∧
        pair e j η a = ∫ t : ℝ, mode e j a t * η t ∂dt := by
    obtain ⟨hNorm,hPairValue⟩ := againstTimeTest_spec hη
    refine ⟨?_,fun a => ?_⟩
    · calc
        ‖pair e j η‖ ≤ ‖againstTimeTest dt η‖ * ‖toMode e j‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖againstTimeTest dt η‖ * 1 := mul_le_mul_of_nonneg_left (hModeNorm e j) (norm_nonneg _)
        _ ≤ (eLpNorm η 2 dt).toReal := by rwa [mul_one]
    · have hre : (fun t => toMode e j a t * η t) =ᵐ[dt] (fun t => mode e j a t * η t) :=
        (hModeRead e j a).mono fun t ht => congrArg (fun z => z * η t) ht
      exact ⟨(hPairValue (toMode e j a)).1.congr hre,
        (hPairValue (toMode e j a)).2.trans (integral_congr_ae hre)⟩
  run_tac liftM (recordBoundary "SAME_ACTUAL_MODAL_COORDINATES_AND_TEST_VALUES")
  refine ⟨pair,hPair,?_⟩
  intro e weighted κ Test asC rhs
  have hTests (j : ℕ) (ψ : ℝ → ℝ) (hTest : Test ψ) :
      MemLp (asC ψ) 2 dt ∧ MemLp (rhs j ψ) 2 dt :=
    actual_drift_time_tests_memLp ((freq e j : ℂ)^2) (κ : ℂ) hTest.1 hTest.2.1
  let Indices := ℕ × {ψ : ℝ → ℝ // Test ψ}
  let err (i : Indices) : (Input e × Input e) →L[ℝ] ℂ :=
    (pair e i.1 (asC i.2.val)).comp (ContinuousLinearMap.snd ℝ (Input e) (Input e)) -
      (pair e i.1 (rhs i.1 i.2.val)).comp (ContinuousLinearMap.fst ℝ (Input e) (Input e))
  let W : Submodule ℝ (Input e × Input e) := ⨅ i : Indices, (err i).ker
  have hEq (i : Indices) (a : Input e × Input e) :
      a ∈ (err i).ker ↔
        (∫ t : ℝ, mode e i.1 a.2 t * asC i.2.val t ∂dt) =
          (∫ t : ℝ, mode e i.1 a.1 t * rhs i.1 i.2.val t ∂dt) := by
    have hC := ((hPair e i.1 (asC i.2.val) (hTests i.1 i.2.val i.2.property).1).2 a.2).2
    have hR := ((hPair e i.1 (rhs i.1 i.2.val) (hTests i.1 i.2.val i.2.property).2).2 a.1).2
    change pair e i.1 (asC i.2.val) a.2 - pair e i.1 (rhs i.1 i.2.val) a.1 = 0 ↔ _
    rw [hC,hR,sub_eq_zero]
  have hClosed : IsClosed (W : Set (Input e × Input e)) := by
    rw [show (W : Set (Input e × Input e)) = ⋂ i : Indices, ((err i).ker : Set _) from
      Submodule.coe_iInf _]
    exact isClosed_iInter fun i => (err i).isClosed_ker
  have hComplete : CompleteSpace W := hClosed.isComplete.completeSpace_coe
  refine ⟨W,?_,hClosed,hComplete,?_,?_⟩
  · ext a
    change a ∈ W ↔ _
    rw [show W = ⨅ i : Indices, (err i).ker from rfl, Submodule.mem_iInf]
    constructor
    · intro h j ψ hψ
      exact (hEq (j,⟨ψ,hψ⟩) a).1 (h (j,⟨ψ,hψ⟩))
    · intro h i
      exact (hEq i a).2 (h i.1 i.2.val i.2.property)
  · intro j ψ hψ
    obtain ⟨hC,hR⟩ := hTests j ψ hψ
    exact ⟨hC,hR, fun a => ⟨((hPair e j (asC ψ) hC).2 a.2).1,
      ((hPair e j (rhs j ψ) hR).2 a.1).1⟩⟩
  · intro aN a ha hmem
    exact hClosed.mem_of_tendsto ha (Eventually.of_forall hmem)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndWeakModesAreClosedInTheirActualPhysicalRead
