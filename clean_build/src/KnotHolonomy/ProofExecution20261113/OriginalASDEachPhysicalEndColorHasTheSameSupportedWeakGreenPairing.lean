import KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquarePartitionAssemblesTheSameNativeParametrix

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEachPhysicalEndColorHasTheSameSupportedWeakGreenPairing

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1279:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c5b1b61c5cb9_B1279_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem real_integral_of_complex {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (p q : A → ℂ) (x y : A → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hpx : ∀ a, (p a).re = x a) (hqy : ∀ a, (q a).re = y a)
    (h : (∫ a, p a ∂μ) = ∫ a, q a ∂μ) :
    (∫ a, x a ∂μ) = ∫ a, y a ∂μ := by
  calc
    _ = ∫ a, (p a).re ∂μ := integral_congr_ae (ae_of_all _ fun a => (hpx a).symm)
    _ = (∫ a, p a ∂μ).re := Complex.reCLM.integral_comp_comm hp
    _ = (∫ a, q a ∂μ).re := congrArg Complex.re h
    _ = ∫ a, (q a).re ∂μ := (Complex.reCLM.integral_comp_comm hq).symm
    _ = _ := integral_congr_ae (ae_of_all _ hqy)

private theorem real_color_integrable {A V : Type*} [MeasurableSpace A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (μ : Measure A)
    (x y : A → V) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    Integrable (fun a => inner ℝ (x a) (y a)) μ :=
  (hx.norm.integrable_mul hy.norm).mono'
    (hx.aestronglyMeasurable.inner hy.aestronglyMeasurable)
    (ae_of_all _ fun a => norm_inner_le_norm (x a) (y a))

private theorem integral_restrict_eq_of_zero_outside {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (D : Set A) (hD : MeasurableSet D) (f : A → ℝ)
    (h : ∀ a, a ∉ D → f a = 0) :
    (∫ a, f a ∂(μ.restrict D)) = ∫ a, f a ∂μ := by
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ D
  · exact indicator_of_mem ha _
  · rw [indicator_of_notMem ha, h a ha]

private theorem paired_real_part {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (x₀ x₁ y₀ y₁ : A) :
    (((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
      Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ)).re =
        inner ℝ x₀ y₀ + inner ℝ x₁ y₁ := by
  simp [Complex.mul_re]

run_cmd recordBoundary "REAL_PART_AND_SAME_RESTRICTED_MEASURE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_original_physical_end_green_law_holds_for_each_supported_real_test :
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
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let Δ := scalarNativeDeltaCore S.bundle J g Aref Dref;
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 2;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) → S.BoundaryIsFlat →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
          let Kb := ASDGeometry.endKnot (K := K) e;
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let EndR := Lp Color 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
          let V := lp (fun _ : ℕ => ℂ) 2;
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          let paired := fun (x₀ x₁ y₀ y₁ : Color) =>
            ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
              Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (C : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] EndH),
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
              (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
              let F := scalarFourierModes b;
              let q := normalWeight freq e;
              let τ := normalTimeFrequency;
              let ang := fun a : ℝ × ℕ => freq e a.2;
              let δ := S.delta false;
              ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
                (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (q a : ℂ)⁻¹ * F f a) →
                (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                  fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                ∃ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) ∧
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) ∧
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) ∧
                  let read := fun (q : P) (x : ASDAdjoint.Fiber S.bundle q) =>
                    (idColor (originalActualAdjointEndCoefficient S.bundle e q x) : Color);
                  let u := fun (s : Core) (q : region e) => read q.val (s.val.val q.val 0);
                  let ustar := fun (s : Core) (q : region e) =>
                    read q.val (φ q.val • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) q.val 0);
                  (∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ (s₀ s₁ : Core),
                      (∀ q : region e, readTime e q.val ∉ Set.Icc a b →
                        s₀.val.val q.val 0 = 0 ∧ s₁.val.val q.val 0 = 0) →
                    MemLp (u s₀) 2 (physVol e) ∧ MemLp (u s₁) 2 (physVol e) ∧
                    MemLp (ustar s₀) 2 (physVol e) ∧ MemLp (ustar s₁) 2 (physVol e) ∧
                    ∀ f : L,
                      let left := fun q : region e =>
                        paired (Local 0 (Bop f) q) (Local 1 (Bop f) q) (u s₀ q) (u s₁ q);
                      let right := fun q : region e =>
                        paired (Local 0 (T0 f) q) (Local 1 (T0 f) q) (ustar s₀ q) (ustar s₁ q);
                      Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                      (∫ q : region e, left q ∂(physVol e)) =
                        ∫ q : region e, right q ∂(physVol e)) ∧
                  ∀ (Kphys : Set P), IsClosed Kphys →
                    ∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ s : Core,
                      (∀ p : P, p ∉ Kphys → s.val.val p = 0) →
                      (∀ q : region e, readTime e q.val ∉ Icc a b → s.val.val q.val 0 = 0) →
                      (∀ q : region e, q.val ∉ Kphys → u s q = 0 ∧ ustar s q = 0) ∧
                      MemLp (u s) 2 (physVol e) ∧ MemLp (ustar s) 2 (physVol e) ∧
                      ∀ (D : Set (region e : Set P)), MeasurableSet D →
                        (∀ q : region e, q.val ∈ Kphys → q ∈ D) →
                        ∀ (f : L) (j : Fin 2),
                          let left := fun q : region e =>
                            inner ℝ (Local j (Bop f) q) (u s q);
                          let right := fun q : region e =>
                            inner ℝ (Local j (T0 f) q) (ustar s q);
                          Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                          (∫ q : region e, left q ∂((physVol e).restrict D)) =
                            ∫ q : region e, right q ∂((physVol e).restrict D) := by
  classical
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ Core
    hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hPoint,hReadTime,hVol,hPhysical⟩ :=
    OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity.the_same_original_physical_end_obeys_its_exact_weighted_spectral_green_identity
      S hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hGreen⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full, Local, hNorm, hFull, hLocal, ?_⟩
  intro read u ustar
  refine ⟨hGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_PHYSICAL_CHART_AND_COMPLEX_GREEN")
  let S' : ASDSetup.Raw.{u} disk ν omega := { S with weight := fun p => (S.weight p)⁻¹ }
  have hRecSupport (Kphys : Set P) (hK : IsClosed Kphys) (s : Core)
      (hs : ∀ p : P, p ∉ Kphys → s.val.val p = 0) (p : P) (hp : p ∉ Kphys) :
      φ p • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) p = 0 := by
    have h :=
      (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
        S' Kphys hK).1 s hs p hp
    change ((φ p)⁻¹)⁻¹ • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) p = 0 at h
    simpa only [inv_inv] using h
  have hRead0 (p : P) : read p 0 = 0 := by
    let R : ASDAdjoint.Fiber S.bundle p →L[ℝ] Color :=
      idColor.toLinearIsometry.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle e p)
    have hR (x : ASDAdjoint.Fiber S.bundle p) : R x = read p x :=
      congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value S.bundle e p x)
    rw [← hR, map_zero]
  have hOrb0 : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 0 := by
    intro p
    refine ⟨0,contDiffOn_const,?_,?_⟩
    · intro z v
      simp only [Pi.zero_apply, zero_apply, map_zero]
    · intro m z hz v
      simp only [Pi.zero_apply, zero_apply, map_zero]
  let sZ : Core := ⟨CovariantSobolev.zeroCore (n := 4) ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis S.measure (fun _ => 1) 0 2, hOrb0⟩
  have hzTensor (p : P) : sZ.val.val p = 0 := rfl
  have hSupport (Kphys : Set P) (hK : IsClosed Kphys) (s : Core)
      (hs : ∀ p : P, p ∉ Kphys → s.val.val p = 0)
      (q : region e) (hq : q.val ∉ Kphys) : u s q = 0 ∧ ustar s q = 0 := by
    have h0 : s.val.val q.val 0 = 0 := by rw [hs q.val hq, zero_apply]
    have h1 : (φ q.val • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) q.val) 0 = 0 := by
      rw [hRecSupport Kphys hK s hs q.val hq, zero_apply]
    refine ⟨?_,?_⟩
    · change read q.val (s.val.val q.val 0) = _
      rw [h0,hRead0]
    · change read q.val ((φ q.val • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) q.val) 0) = _
      rw [h1,hRead0]
  have hZero (q : region e) : u sZ q = 0 ∧ ustar sZ q = 0 :=
    hSupport ∅ isClosed_empty sZ (fun p _ => hzTensor p) q (notMem_empty _)
  run_tac liftM (recordBoundary "SAME_RECIPROCAL_NATIVE_SUPPORT_AND_ZERO_CORE")
  intro Kphys hK a b ha hab s hs hBand
  have hzBand (q : region e) : sZ.val.val q.val 0 = 0 := by rw [hzTensor, zero_apply]
  have hFirst :=
    hGreen a b ha hab s sZ (fun q hq => ⟨hBand q hq, hzBand q⟩)
  have hSecond :=
    hGreen a b ha hab sZ s (fun q hq => ⟨hzBand q, hBand q hq⟩)
  refine ⟨hSupport Kphys hK s hs, hFirst.1, hFirst.2.2.1, ?_⟩
  intro D hD hSub f j left right
  have hIL : Integrable left (physVol e) :=
    real_color_integrable (physVol e) (Local j (Bop f)) (u s) (Lp.memLp _) hFirst.1
  have hIR : Integrable right (physVol e) :=
    real_color_integrable (physVol e) (Local j (T0 f)) (ustar s) (Lp.memLp _) hFirst.2.2.1
  have hInt : (∫ q, left q ∂(physVol e)) = ∫ q, right q ∂(physVol e) := by
    fin_cases j
    · obtain ⟨hl,hr,he⟩ := hFirst.2.2.2.2 f
      refine real_integral_of_complex (physVol e) _ _ left right hl hr ?_ ?_ he
      · intro q
        change (paired (Local 0 (Bop f) q) (Local 1 (Bop f) q) (u s q) (u sZ q)).re =
          inner ℝ (Local 0 (Bop f) q) (u s q)
        exact (paired_real_part _ _ _ _).trans (by rw [(hZero q).1,inner_zero_right,add_zero])
      · intro q
        change (paired (Local 0 (T0 f) q) (Local 1 (T0 f) q) (ustar s q) (ustar sZ q)).re =
          inner ℝ (Local 0 (T0 f) q) (ustar s q)
        exact (paired_real_part _ _ _ _).trans (by rw [(hZero q).2,inner_zero_right,add_zero])
    · obtain ⟨hl,hr,he⟩ := hSecond.2.2.2.2 f
      refine real_integral_of_complex (physVol e) _ _ left right hl hr ?_ ?_ he
      · intro q
        change (paired (Local 0 (Bop f) q) (Local 1 (Bop f) q) (u sZ q) (u s q)).re =
          inner ℝ (Local 1 (Bop f) q) (u s q)
        exact (paired_real_part _ _ _ _).trans (by rw [(hZero q).1,inner_zero_right,zero_add])
      · intro q
        change (paired (Local 0 (T0 f) q) (Local 1 (T0 f) q) (ustar sZ q) (ustar s q)).re =
          inner ℝ (Local 1 (T0 f) q) (ustar s q)
        exact (paired_real_part _ _ _ _).trans (by rw [(hZero q).2,inner_zero_right,zero_add])
  have hZeroL (q : region e) (hq : q ∉ D) : left q = 0 := by
    change inner ℝ (Local j (Bop f) q) (u s q) = _
    rw [(hSupport Kphys hK s hs q (fun hp => hq (hSub q hp))).1, inner_zero_right]
  have hZeroR (q : region e) (hq : q ∉ D) : right q = 0 := by
    change inner ℝ (Local j (T0 f) q) (ustar s q) = _
    rw [(hSupport Kphys hK s hs q (fun hp => hq (hSub q hp))).2, inner_zero_right]
  refine ⟨hIL,hIR,?_⟩
  exact (integral_restrict_eq_of_zero_outside (physVol e) D hD left hZeroL).trans
    (hInt.trans (integral_restrict_eq_of_zero_outside (physVol e) D hD right hZeroR).symm)

run_cmd recordBoundary "BOTH_SAME_REAL_COLOR_WEAK_TESTS_ON_LITERAL_RESTRICTION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEachPhysicalEndColorHasTheSameSupportedWeakGreenPairing
