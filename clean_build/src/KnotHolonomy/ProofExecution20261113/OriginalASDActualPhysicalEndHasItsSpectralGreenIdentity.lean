import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndReadsItsSameSpectralColorsAndPairings
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorAndAngularJetsGiveTheSameSpectralGreenPairing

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1259:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_10d33590a5f6_B1259_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem product_memLp_of_bounded_time_support {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] (μ : Measure X) [IsFiniteMeasure μ]
    (a b C : ℝ) (hC : 0 ≤ C) (f : X × ℝ → A) (hf : StronglyMeasurable f)
    (hBound : ∀ x t, ‖f (x,t)‖ ≤ C) (hZero : ∀ x t, t ∉ Icc a b → f (x,t) = 0) :
    MemLp f 2 (μ.prod (volume : Measure ℝ)) := by
  let S : Set (X × ℝ) := Set.univ ×ˢ Icc a b
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hFinite : (μ.prod (volume : Measure ℝ)) S ≠ (⊤ : ℝ≥0∞) := by
    change (μ.prod (volume : Measure ℝ)) (Set.univ ×ˢ Icc a b) ≠ (⊤ : ℝ≥0∞)
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top
  have hMem : MemLp (S.indicator fun _ => C) 2 (μ.prod (volume : Measure ℝ)) :=
    memLp_indicator_const 2 hS C (Or.inr hFinite)
  apply hMem.of_le hf.aestronglyMeasurable
  exact Eventually.of_forall fun (p : X × ℝ) => by
    by_cases h : p.2 ∈ Icc a b
    · have hp : p ∈ S := ⟨mem_univ _, h⟩
      rw [indicator_of_mem hp, Real.norm_of_nonneg hC]
      exact hBound p.1 p.2
    · rw [show f p = 0 from hZero p.1 p.2 h]
      simpa only [norm_zero] using norm_nonneg ((S.indicator fun _ => C) p)


private theorem cylinder_measurePreserving
    {X P : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure X) (μ : Measure P) (s : Set P) (hs : IsOpen s)
    (c : X ≃ₜ s) (h : Measure.map (fun p => (c p).val) m = μ.restrict s) :
    MeasurePreserving c m (Measure.comap (Subtype.val : s → P) μ) := by
  let i : s → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hs.measurableSet
  have hc : Measurable c := c.continuous.measurable
  refine ⟨hc, hi.map_injective ?_⟩
  change Measure.map i (Measure.map c m) = Measure.map i (Measure.comap i μ)
  rw [Measure.map_map hi.measurable hc, map_comap_subtype_coe hs.measurableSet μ]
  exact h

private theorem actual_test_l2_and_read
    {X P Y A : Type*} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (m : Measure X) (n : Measure P) (μ : Measure Y)
    (c : X ≃ᵐ P) (hc : MeasurePreserving c m n)
    (emb : X → Y) (he : MeasurePreserving emb m μ)
    (U : Lp A 2 n ≃ₗᵢ[ℝ] Lp A 2 m)
    (hBack : ∀ v : Lp A 2 m, (fun q => U.symm v q) =ᵐ[n] fun q => v (c.symm q))
    (w : P → A) (v : Y → A) (hv : MemLp v 2 μ)
    (hW : ∀ z : X, w (c z) = v (emb z)) :
    ∃ hw : MemLp w 2 n, (fun z => U (hw.toLp w) z) =ᵐ[m] fun z => v (emb z) := by
  let hvPull := hv.comp_measurePreserving he
  let vX := hvPull.toLp (v ∘ emb)
  have hRev : MeasurePreserving c.symm n m := MeasurePreserving.symm c hc
  have hVal : (fun q => U.symm vX q) =ᵐ[n] w := by
    filter_upwards [hBack vX, hRev.quasiMeasurePreserving.ae hvPull.coeFn_toLp] with q hb hvq
    have hvq' : vX (c.symm q) = v (emb (c.symm q)) := hvq
    exact hb.trans (hvq'.trans ((hW (c.symm q)).symm.trans (congrArg w (c.apply_symm_apply q))))
  have hw : MemLp w 2 n := (memLp_congr_ae hVal).mp (Lp.memLp (U.symm vX))
  have hu : hw.toLp w = U.symm vX := Lp.ext (hw.coeFn_toLp.trans hVal.symm)
  refine ⟨hw, ?_⟩
  rw [hu, U.apply_symm_apply]
  exact hvPull.coeFn_toLp

private def pairedColor {A : Type*} [Inner ℝ A] (x₀ x₁ y₀ y₁ : A) : ℂ :=
  ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
    Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ)

private theorem pairedColor_integral
    {X : Type*} [MeasurableSpace X] {A : Type*} [Inner ℝ A]
    (μ : Measure X) (g₀ g₁ w₀ w₁ : X → A)
    (h00 : Integrable (fun p => inner ℝ (g₀ p) (w₀ p)) μ)
    (h11 : Integrable (fun p => inner ℝ (g₁ p) (w₁ p)) μ)
    (h01 : Integrable (fun p => inner ℝ (g₀ p) (w₁ p)) μ)
    (h10 : Integrable (fun p => inner ℝ (g₁ p) (w₀ p)) μ) :
    Integrable (fun p => pairedColor (g₀ p) (g₁ p) (w₀ p) (w₁ p)) μ ∧
    (∫ p, pairedColor (g₀ p) (g₁ p) (w₀ p) (w₁ p) ∂μ) =
      (((∫ p, inner ℝ (g₀ p) (w₀ p) ∂μ) + (∫ p, inner ℝ (g₁ p) (w₁ p) ∂μ) : ℝ) : ℂ) +
      Complex.I * (((∫ p, inner ℝ (g₀ p) (w₁ p) ∂μ) - (∫ p, inner ℝ (g₁ p) (w₀ p) ∂μ) : ℝ) : ℂ) := by
  let re := fun p => inner ℝ (g₀ p) (w₀ p) + inner ℝ (g₁ p) (w₁ p)
  let im := fun p => inner ℝ (g₀ p) (w₁ p) - inner ℝ (g₁ p) (w₀ p)
  have hr : Integrable re μ := h00.add h11
  have hi : Integrable im μ := h01.sub h10
  refine ⟨hr.ofReal.add (hi.ofReal.const_mul Complex.I), ?_⟩
  calc
    (∫ p, pairedColor (g₀ p) (g₁ p) (w₀ p) (w₁ p) ∂μ) =
        (∫ p, (re p : ℂ) ∂μ) + (∫ p, Complex.I * (im p : ℂ) ∂μ) :=
      integral_add hr.ofReal (hi.ofReal.const_mul Complex.I)
    _ = _ := by
      rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
      unfold re im
      rw [integral_add h00 h11, integral_sub h01 h10]

run_cmd recordBoundary "PHYSICAL_CYLINDER_COMAP_AND_PAIRED_INTEGRAL"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_original_physical_end_obeys_its_exact_weighted_spectral_green_identity :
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
                  ∀ (a b : ℝ), 1 < a → a ≤ b →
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
                        ∫ q : region e, right q ∂(physVol e) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ Core
    hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hPoint,hReadTime,hVol,U,hForward,hBackward,_,hColor⟩ :=
    OriginalASDPhysicalEndReadsItsSameSpectralColorsAndPairings.the_actual_physical_end_reads_both_spectral_colors_with_the_same_pairing
      S hGeom region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    bas freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨hMeasureEmb,hMaps⟩ := hColor e hν
  obtain ⟨Full,Local,hFull,hLocal,hNorm,hPair⟩ := hMaps C
  have hReadFull (w : L) : ∀ᵐ t ∂dt,
      ((fun y : B => (C (w t)).fst y) =ᵐ[μ] fun y => Full 0 w (y,t)) ∧
      ((fun y : B => (C (w t)).snd y) =ᵐ[μ] fun y => Full 1 w (y,t)) := by
    filter_upwards [hFull 0 w, hFull 1 w] with t h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  refine ⟨Full,Local,hNorm,hReadFull,?_,?_⟩
  · intro j w
    exact (hForward e (Local j w)).symm.trans (hLocal j w)
  intro read u ustar a b ha hab s₀ s₁ hCut
  run_tac liftM (recordBoundary "SAME_ACTUAL_CHART_AND_SPECTRAL_COLOR_MAPS")
  let emb (p : Cyl e) : B × ℝ := (p.1,p.2.val)
  let c := (cyl e).toMeasurableEquiv
  have hc : MeasurePreserving c (cylVol e) (physVol e) :=
    cylinder_measurePreserving (cylVol e) S.measure (region e) (hOpen e) (cyl e) (hVol e)
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  let tailSet : Set (B × ℝ) := univ ×ˢ timeSet
  have hTail : (baseVol e).prod (dt.restrict timeSet) = (μ.prod dt).restrict tailSet := by
    change (baseVol e).prod (dt.restrict timeSet) =
      ((baseVol e).prod dt).restrict (univ ×ˢ timeSet)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hEmbMeas : Measurable emb := measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hEmb : MeasurePreserving emb (cylVol e) ((μ.prod dt).restrict tailSet) :=
    ⟨hEmbMeas, hMeasureEmb.trans hTail⟩
  let κ := normalShift δ e
  obtain ⟨hp, hCore⟩ :=
    OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs.the_same_compact_end_core_has_its_joint_angular_and_time_test
      S hGeom hReg e (region e) (hOpen e) (hRegion e) hν z₀ ι hι hFlat
  let point := fun (y : B) (tm : Completion.PositiveTime) =>
    ASDGeometry.endPoint G e (y.val,tm) (hp y tm)
  let toTime (tm : Completion.PositiveTime) (ht : 1 < tm.val) : Time := ⟨tm.val,ht⟩
  have hSamePoint (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) :
      (cyl e (y,toTime tm ht)).val = point y tm := by
    apply Subtype.ext
    exact hPoint e (y,toTime tm ht)
  have hProfiles (s : Core)
      (hSupport : ∀ z : region e, readTime e z.val ∉ Icc a b → s.val.val z.val 0 = 0) :
      ∃ (M : ℝ) (f : Fin 3 → B × ℝ → Color) (fww : B × ℝ → Color),
        0 ≤ M ∧ (∀ j, StronglyMeasurable (f j)) ∧
        (∀ (j : Fin 2) (y : B) (t : ℝ),
          HasDerivAt (fun r : ℝ => f j.castSucc (y,r)) (f j.succ (y,t)) t) ∧
        (∀ y : B, Continuous (fun t : ℝ => f 2 (y,t))) ∧
        (∀ j y t, ‖f j (y,t)‖ ≤ M) ∧
        (∀ y t, t ∉ Icc a b → (∀ j : Fin 3, f j (y,t) = 0) ∧ fww (y,t) = 0) ∧
        MemLp fww 2 (μ.prod dt) ∧
        (∀ t : ℝ, ∃ (s a2 : EndR) (v : EndH),
          ((fun y : B => s y) =ᵐ[μ] fun y => f 0 (y,t)) ∧
          ((fun y : B => a2 y) =ᵐ[μ] fun y => fww (y,t)) ∧
          (ι s,v) ∈ T.graph ∧ (v,ι a2) ∈ T.graph) ∧
        (∀ z : Cyl e, u s (cyl e z) = f 0 (emb z)) ∧
        ∀ z : Cyl e, ustar s (cyl e z) =
          fww (emb z) - f 2 (emb z) + (2 * κ) • f 1 (emb z) - κ^2 • f 0 (emb z) := by
    have hs (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) (hout : tm.val ∉ Icc a b) :
        s.val.val (point y tm) 0 = 0 := by
      have hread : readTime e (cyl e (y,toTime tm ht)).val = tm.val := hReadTime e _
      rw [← hSamePoint y tm ht]
      apply hSupport
      rwa [hread]
    obtain ⟨M,f,fww,hM,hMeas,_,hDeriv,hCont,hBound,_,hZero,hLp,hGraph,hEnd⟩ :=
      hCore s a b ha hab hs
    refine ⟨M,f,fww,hM,hMeas,hDeriv,hCont,hBound,hZero,hLp,hGraph,?_⟩
    constructor <;> intro z
    · let tm : Completion.PositiveTime := ⟨z.2.val, by
        change (0 : ℝ) < z.2.val
        exact (by norm_num : (0 : ℝ) < 1).trans z.2.property⟩
      have hPoint' : (cyl e z).val = point z.1 tm := hSamePoint z.1 tm z.2.property
      obtain ⟨sl,hsl⟩ := hEnd tm z.2.property
      have hy : sl z.1 = read (point z.1 tm) (s.val.val (point z.1 tm) 0) := (hsl z.1).1
      have hf : f 0 (emb z) = sl z.1 := (hsl z.1).2.2.1
      change read (cyl e z).val (s.val.val (cyl e z).val 0) = _
      rw [hPoint']
      exact (hf.trans hy).symm
    · let tm : Completion.PositiveTime := ⟨z.2.val, by
        change (0 : ℝ) < z.2.val
        exact (by norm_num : (0 : ℝ) < 1).trans z.2.property⟩
      have hPoint' : (cyl e z).val = point z.1 tm := hSamePoint z.1 tm z.2.property
      obtain ⟨sl,hsl⟩ := hEnd tm z.2.property
      change read (cyl e z).val (φ (cyl e z).val •
        Δ (fun p : P => (φ p)⁻¹ • s.val.val p) (cyl e z).val 0) = _
      rw [hPoint']
      exact (hsl z.1).2.2.2.2.2.2.2
  obtain ⟨M₀,f₀,ww₀,hM₀,hm₀,hd₀,hc₀,hb₀,hz₀,hww₀,hg₀,hu₀,hs₀⟩ :=
    hProfiles s₀ (fun z hz => (hCut z hz).1)
  obtain ⟨M₁,f₁,ww₁,hM₁,hm₁,hd₁,hc₁,hb₁,hz₁,hww₁,hg₁,hu₁,hs₁⟩ :=
    hProfiles s₁ (fun z hz => (hCut z hz).2)
  run_tac liftM (recordBoundary "ORIGINAL_TWO_NATIVE_CORES_AND_SAME_ANGULAR_TESTS")
  have hG : ∀ᵐ t ∂dt, ∃ (s0 s1 a0 a1 : EndR) (mid : W),
      ((fun y : B => s0 y) =ᵐ[μ] fun y => f₀ 0 (y,t)) ∧
      ((fun y : B => s1 y) =ᵐ[μ] fun y => f₁ 0 (y,t)) ∧
      ((fun y : B => a0 y) =ᵐ[μ] fun y => ww₀ (y,t)) ∧
      ((fun y : B => a1 y) =ᵐ[μ] fun y => ww₁ (y,t)) ∧
      pairGraph (WithLp.toLp 2 (ι s0,ι s1)) mid ∧
      pairGraph mid (WithLp.toLp 2 (ι a0,ι a1)) := by
    apply Eventually.of_forall
    intro t
    obtain ⟨s0,a0,v0,hs0,ha0,hg00,hg01⟩ := hg₀ t
    obtain ⟨s1,a1,v1,hs1,ha1,hg10,hg11⟩ := hg₁ t
    exact ⟨s0,s1,a0,a1,WithLp.toLp 2 (v0,v1),hs0,hs1,ha0,ha1,⟨hg00,hg10⟩,⟨hg01,hg11⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hTest₀,hTest₁,hGreen⟩ :=
    OriginalASDPhysicalColorAndAngularJetsGiveTheSameSpectralGreenPairing.the_same_original_physical_two_color_angular_and_time_tests_give_Green
      S e hν z₀ bas freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop a b (max M₀ M₁) ha hab
      (hM₀.trans (le_max_left _ _)) f₀ f₁
      (fun j => ⟨hm₀ j,hm₁ j⟩) (fun j y t => ⟨hd₀ j y t,hd₁ j y t⟩)
      (fun y => ⟨hc₀ y,hc₁ y⟩)
      (fun j y t => ⟨(hb₀ j y t).trans (le_max_left _ _), (hb₁ j y t).trans (le_max_right _ _)⟩)
      (fun y t ht => ⟨(hz₀ y t ht).1 0,(hz₁ y t ht).1 0⟩) ww₀ ww₁ hww₀ hww₁ hG
  let test₀ (p : B × ℝ) := ww₀ p - f₀ 2 p + (2 * κ) • f₀ 1 p - κ^2 • f₀ 0 p
  let test₁ (p : B × ℝ) := ww₁ p - f₁ 2 p + (2 * κ) • f₁ 1 p - κ^2 • f₁ 0 p
  have hOff (p : B × ℝ) (ht : p.2 ≤ 1) : p.2 ∉ Icc a b :=
    fun hp => (not_le_of_gt (ht.trans_lt ha)) hp.1
  have htest₀ (p : B × ℝ) (ht : p.2 ≤ 1) : test₀ p = 0 := by
    obtain ⟨h,hw⟩ := hz₀ p.1 p.2 (hOff p ht)
    rcases p with ⟨y,t⟩
    simp only [test₀, hw, h 0, h 1, h 2, smul_zero, sub_zero, add_zero]
  have htest₁ (p : B × ℝ) (ht : p.2 ≤ 1) : test₁ p = 0 := by
    obtain ⟨h,hw⟩ := hz₁ p.1 p.2 (hOff p ht)
    rcases p with ⟨y,t⟩
    simp only [test₁, hw, h 0, h 1, h 2, smul_zero, sub_zero, add_zero]
  have hF₀ : MemLp (f₀ 0) 2 (μ.prod dt) :=
    product_memLp_of_bounded_time_support μ a b M₀ hM₀ (f₀ 0) (hm₀ 0) (hb₀ 0)
      (fun y t ht => (hz₀ y t ht).1 0)
  have hF₁ : MemLp (f₁ 0) 2 (μ.prod dt) :=
    product_memLp_of_bounded_time_support μ a b M₁ hM₁ (f₁ 0) (hm₁ 0) (hb₁ 0)
      (fun y t ht => (hz₁ y t ht).1 0)
  have hTransport (w : ↥(region e) → Color) (v : B × ℝ → Color)
      (hv : MemLp v 2 (μ.prod dt)) (hw : ∀ z : Cyl e, w (cyl e z) = v (emb z)) :
      ∃ hw : MemLp w 2 (physVol e),
        (fun z => U e (hw.toLp w) z) =ᵐ[cylVol e] fun z => v (emb z) := by
    exact actual_test_l2_and_read (cylVol e) (physVol e) ((μ.prod dt).restrict tailSet)
      c hc emb hEmb (U e) (hBackward e) w v (hv.mono_measure Measure.restrict_le_self) hw
  obtain ⟨huL₀,huRead₀⟩ := hTransport (u s₀) (f₀ 0) hF₀ hu₀
  obtain ⟨huL₁,huRead₁⟩ := hTransport (u s₁) (f₁ 0) hF₁ hu₁
  obtain ⟨hsL₀,hsRead₀⟩ := hTransport (ustar s₀) test₀ hTest₀ hs₀
  obtain ⟨hsL₁,hsRead₁⟩ := hTransport (ustar s₁) test₁ hTest₁ hs₁
  run_tac liftM (recordBoundary "SAME_SPECTRAL_GREEN_AND_CYLINDER_TESTS")
  have hReal (j : Fin 2) (f : L) (w : ↥(region e) → Color) (v : B × ℝ → Color)
      (hw : MemLp w 2 (physVol e)) (hv : MemLp v 2 (μ.prod dt))
      (hz : ∀ p : B × ℝ, p.2 ≤ 1 → v p = 0)
      (hEq : (fun z => U e (hw.toLp w) z) =ᵐ[cylVol e] fun z => v (emb z)) :
      Integrable (fun p => inner ℝ (Local j f p) (w p)) (physVol e) ∧
      Integrable (fun p => inner ℝ (Full j f p) (v p)) (μ.prod dt) ∧
      (∫ p, inner ℝ (Local j f p) (w p) ∂(physVol e)) =
        ∫ p, inner ℝ (Full j f p) (v p) ∂(μ.prod dt) := by
    obtain ⟨hi,hj,he⟩ := hPair j f (hw.toLp w) v hv hz hEq
    have hGerm : (fun p => inner ℝ (Local j f p) (hw.toLp w p)) =ᵐ[physVol e]
        fun p => inner ℝ (Local j f p) (w p) := by
      filter_upwards [hw.coeFn_toLp] with p hp
      exact congrArg (fun x => inner ℝ (Local j f p) x) hp
    exact ⟨hi.congr hGerm,hj,(integral_congr_ae hGerm).symm.trans he⟩
  have hPairTransport (f : L)
      (w₀ w₁ : ↥(region e) → Color) (v₀ v₁ : B × ℝ → Color)
      (hw₀ : MemLp w₀ 2 (physVol e)) (hw₁ : MemLp w₁ 2 (physVol e))
      (hv₀ : MemLp v₀ 2 (μ.prod dt)) (hv₁ : MemLp v₁ 2 (μ.prod dt))
      (hz₀ : ∀ p : B × ℝ, p.2 ≤ 1 → v₀ p = 0) (hz₁ : ∀ p : B × ℝ, p.2 ≤ 1 → v₁ p = 0)
      (h₀ : (fun z => U e (hw₀.toLp w₀) z) =ᵐ[cylVol e] fun z => v₀ (emb z))
      (h₁ : (fun z => U e (hw₁.toLp w₁) z) =ᵐ[cylVol e] fun z => v₁ (emb z)) :
      Integrable (fun p => paired (Local 0 f p) (Local 1 f p) (w₀ p) (w₁ p)) (physVol e) ∧
      (∫ p, paired (Local 0 f p) (Local 1 f p) (w₀ p) (w₁ p) ∂(physVol e)) =
        ∫ p, paired (Full 0 f p) (Full 1 f p) (v₀ p) (v₁ p) ∂(μ.prod dt) := by
    obtain ⟨hl00,hr00,he00⟩ := hReal 0 f w₀ v₀ hw₀ hv₀ hz₀ h₀
    obtain ⟨hl11,hr11,he11⟩ := hReal 1 f w₁ v₁ hw₁ hv₁ hz₁ h₁
    obtain ⟨hl01,hr01,he01⟩ := hReal 0 f w₁ v₁ hw₁ hv₁ hz₁ h₁
    obtain ⟨hl10,hr10,he10⟩ := hReal 1 f w₀ v₀ hw₀ hv₀ hz₀ h₀
    obtain ⟨hl,heL⟩ := pairedColor_integral (physVol e) (Local 0 f) (Local 1 f) w₀ w₁
      hl00 hl11 hl01 hl10
    obtain ⟨_,heR⟩ := pairedColor_integral (μ.prod dt) (Full 0 f) (Full 1 f) v₀ v₁
      hr00 hr11 hr01 hr10
    refine ⟨hl,?_⟩
    change (∫ p, pairedColor (Local 0 f p) (Local 1 f p) (w₀ p) (w₁ p) ∂(physVol e)) =
      ∫ p, pairedColor (Full 0 f p) (Full 1 f p) (v₀ p) (v₁ p) ∂(μ.prod dt)
    rw [heL,heR,he00,he11,he01,he10]
  refine ⟨huL₀,huL₁,hsL₀,hsL₁,?_⟩
  intro f left right
  obtain ⟨hIₗ,heₗ⟩ := hPairTransport (Bop f) (u s₀) (u s₁) (f₀ 0) (f₁ 0)
    huL₀ huL₁ hF₀ hF₁ (fun p ht => (hz₀ p.1 p.2 (hOff p ht)).1 0)
    (fun p ht => (hz₁ p.1 p.2 (hOff p ht)).1 0) huRead₀ huRead₁
  obtain ⟨hIᵣ,heᵣ⟩ := hPairTransport (T0 f) (ustar s₀) (ustar s₁) test₀ test₁
    hsL₀ hsL₁ hTest₀ hTest₁ htest₀ htest₁ hsRead₀ hsRead₁
  obtain ⟨_,_,he⟩ := hGreen f (Full 0 (Bop f)) (Full 1 (Bop f))
    (Full 0 (T0 f)) (Full 1 (T0 f)) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (hReadFull (Bop f)) (hReadFull (T0 f))
  exact ⟨hIₗ,hIᵣ,heₗ.trans (he.trans heᵣ.symm)⟩

run_cmd recordBoundary "SAME_SPECTRAL_GREEN_ON_LITERAL_PHYSICAL_VOLUME"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity
