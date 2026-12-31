import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameEndGreenValueHasFourJettedFullAxisSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDExactFlatGreenInputsGiveOneBoundedLocalJetMap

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

open scoped Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Family.KnotTubeMap

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndFlatGreenJetsAreOneBoundedInput

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1336:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_36be7739f299_B1336_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  let ad0 := ASDAdjoint.AdjointModel;
  let adjFib := ASDAdjoint.Fiber S.bundle;
  let tanFib := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 adjFib q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 adjFib a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) tanFib a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) tanFib q).symmL ℝ q))) →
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
                  (∀ (Kphys : Set P), IsClosed Kphys →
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
                            ∫ q : region e, right q ∂((physVol e).restrict D)) ∧
                  (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
                  ∀ (s : Completion.Surface disk) (basePoint : P),
                    let V4 := Model 4;
                    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                    let ad := ASDAdjoint.AdjointModel;
                    let Cb := S.atlas.charts s;
                    let U := ASDGeometry.uniformizingSource G ν Cb.chart;
                    let F := ASDGeometry.uniformizingMap G ν Cb.chart;
                    let off := ASDAdjoint.OffAxisSource (G := G) ν Cb.chart;
                    let pc := fun z : off => ASDAdjoint.coverPoint ν Cb.chart z;
                    let ec := originalComplementAdaptedChart G Cb.chart basePoint;
                    let ht := actualCompletedHeight disk;
                    let x₀ := Cb.chart.chart.symm (Completion.surfaceMap disk s);
                    ∀ (t₀ : Completion.PositiveTime) (a b₀ : ℝ), 1 < a →
                      a < t₀.val → t₀.val < b₀ →
                      ∀ (base : B) (c k₀ : Circle) (R S₀ : ℝ),
                        k₀ ∈ tubeLongitudeArc c → 0 < R → R ≤ innerRadius Kb → R ≤ S₀ →
                        F x₀ = endMap e (Kb k₀,t₀) →
                        ∀ (ell : ℕ) (q₀ : ℚ), (ν : ℝ) * (q₀ : ℝ) = (ell : ℝ) →
                          ∀ (β : (c : Circle) → TangentSpace (𝓡 1) c →L[ℝ] ℝ)
                            (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
                              (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2)),
                            KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeCollarNormalForm Kb A (q₀ : ℝ) β S₀ →
                            ∃ δ₀ : ℝ,
                              let W := Metric.ball x₀ δ₀;
                              0 < δ₀ ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
                              (∀ x ∈ closure W, 1 < ht (F x)) ∧
                              (∀ z : off, z.val ∈ closure W → pc z ∈ region e ∧ pc z ∈ ec.target) ∧
                              (∀ (L : V4 ≃ₗᵢ[ℝ] V4) (j : ℤ),
                                (∀ x : V4, L x = ASDAdjoint.deckCoordinates ν j x) →
                                MapsTo L W W) ∧
                              ∀ (w : V4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
                                (∀ z : off, w z.val = φ (pc z)) →
                              ∀ (Gamma : Subgroup ((V4 ≃ₗᵢ[ℝ] V4) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
                                (∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) U U ∧
                                  MapsTo (h.val.1 : V4 → V4) W W) →
                                let IsActual := fun (h : Gamma) (k : ℤ) =>
                                  (∀ x : V4, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
                                  (∀ v : ad, h.val.2 v = Cb.isotropy k v);
                                (∀ h : Gamma, ∃ k : ℤ, IsActual h k) →
                                (∀ k : ℤ, ∃ h : Gamma, IsActual h k) →
                                (∀ (z : off) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
                                let ρ := fun x : V4 => ENNReal.ofReal
                                  (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x);
                                let μW := ((volume : Measure V4).restrict W).withDensity ρ;
                                let ZR := {z : off // pc z ∈ region e};
                                let p := fun z : ZR => (⟨pc z.val,z.property⟩ : region e);
                                let pos := fun z : ZR => z.val.val;
                                let μZ := ((volume : Measure V4).comap pos).withDensity (ρ ∘ pos);
                                let avg := fun (v : V4 → ad) x =>
                                  (Fintype.card Gamma : ℝ)⁻¹ •
                                    ∑ h : Gamma, h.val.2 (v (h.val.1.symm x));
                                let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                                let EndA := ad →L[ℝ] ad;
                                let mi := fun (M : Mat) => @Inv.inv Mat Matrix.inv M;
                                ∃ (Read : ZR → Color ≃ₗᵢ[ℝ] ad)
                                  (gram : V4 → Mat) (lower : Fin 4 → V4 → EndA) (zero : V4 → EndA),
                                  (∀ (z : ZR) (a : ASDAdjoint.Fiber S.bundle (pc z.val)),
                                    Read z (read (pc z.val) a) = Cb.fiberIsometry z.val a) ∧
                                  ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) ∧
                                  (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
                                  let Pcover := fun (v : V4 → ad) (x : V4) =>
                                    -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
                                      fderiv ℝ (fun y => fderiv ℝ v y (dir j)) x (dir i)) +
                                    (∑ i : Fin 4, lower i x (fderiv ℝ v x (dir i))) + zero x (v x);
                                  (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (v : V4 → ad),
                                    CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ v U →
                                    (∀ z : off, v z.val = Cb.fiberIsometry z (T (pc z) 0)) →
                                    ∀ z : off, Cb.fiberIsometry z ((φ (pc z))⁻¹ •
                                      Δ (fun q => φ q • T q) (pc z) 0) = Pcover v z.val) ∧
                                  let flat := (volume : Measure V4).restrict W;
                                    let Test := fun (v : V4 → ad) =>
                                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
                                    let delta := fun (i : Fin 4) (v : V4 → ad) x => fderiv ℝ v x (dir i);
                                    let Qflat := fun (v : V4 → ad) (x : V4) =>
                                      -(∑ j : Fin 4, ∑ i : Fin 4,
                                        delta j (delta i (fun y => (mi (gram y) i j) • v y)) x) -
                                      (∑ i : Fin 4, delta i (fun y => (lower i y).adjoint (v y)) x) +
                                      (zero x).adjoint (v x);
                                  let act := fun (h : Gamma) (v : V4 → ad) x =>
                                      h.val.2 (v (h.val.1.symm x));
                                  let H := Lp ad 2 flat;
                                  ∃ Cflat > (0 : ℝ),
                                  ∃ Input : Fin 2 → L →L[ℝ] (H × (H × (Fin 4 → H))),
                                    (∀ (j : Fin 2) (f : L),
                                      let v := (Input j f).1;
                                      let g := (Input j f).2.1;
                                      let du := (Input j f).2.2;
                                      ‖v‖ ≤ Cflat * ‖T0 f‖ ∧ ‖g‖ ≤ Cflat * ‖Bop f‖ ∧
                                      (fun z : ZR => v (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                                        (fun z : ZR => Read z (Local j (T0 f) (p z))) ∧
                                      (fun z : ZR => g (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                                        (fun z : ZR => Read z (Local j (Bop f) (p z))) ∧
                                      (∀ h : Gamma,
                                        act h (fun x => v x) =ᵐ[flat] (fun x => v x) ∧
                                        act h (fun x => g x) =ᵐ[flat] (fun x => g x)) ∧
                                      (∀ a, Test a →
                                        (∫ x : V4, inner ℝ (v x) (Qflat a x) ∂flat) =
                                          ∫ x : V4, inner ℝ (g x) (a x) ∂flat) ∧
                                      ∀ i a, Test a →
                                        (∫ x : V4, inner ℝ (du i x) (a x) ∂flat) =
                                          -(∫ x : V4, inner ℝ (v x) (delta i a x) ∂flat)))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem preserve_density_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} {p : X → Y} (hp : MeasurePreserving p m n)
    {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) :
    MeasurePreserving p (m.withDensity (ρ ∘ p)) (n.withDensity ρ) := by
  refine ⟨hp.measurable,?_⟩
  apply Measure.ext
  intro s hs
  let f : Y → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  calc
    _ = ∫⁻ y, f y ∂Measure.map p (m.withDensity (ρ ∘ p)) := (lintegral_indicator_one hs).symm
    _ = ∫⁻ x, f (p x) ∂(m.withDensity (ρ ∘ p)) := lintegral_map hf hp.measurable
    _ = ∫⁻ x, ρ (p x) * f (p x) ∂m :=
      lintegral_withDensity_eq_lintegral_mul m (hρ.comp hp.measurable) (hf.comp hp.measurable)
    _ = ∫⁻ y, ρ y * f y ∂n := hp.lintegral_comp (hρ.mul hf)
    _ = ∫⁻ y, f y ∂(n.withDensity ρ) := (lintegral_withDensity_eq_lintegral_mul n hρ hf).symm
    _ = _ := lintegral_indicator_one hs

private theorem measure_preserving_chart_inclusion {Z V : Type*}
    [MeasurableSpace Z] [MeasurableSpace V] (m : Measure V)
    (pos : Z → V) (hPos : MeasurableEmbedding pos) {W : Set V} (hW : MeasurableSet W)
    {ρ : V → ℝ≥0∞} (hρ : Measurable ρ) (hRange : ∀ᵐ x ∂m.restrict W, x ∈ range pos) :
    MeasurePreserving pos (((m.comap pos).withDensity (ρ ∘ pos)).restrict (pos ⁻¹' W))
      ((m.restrict W).withDensity ρ) := by
  have hp : MeasurePreserving pos ((m.comap pos).restrict (pos ⁻¹' W)) (m.restrict W) := by
    refine ⟨hPos.measurable,?_⟩
    rw [← hPos.comap_restrict, hPos.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem hRange
  rw [restrict_withDensity (hPos.measurable hW)]
  exact preserve_density_pullback hp hρ

private theorem bounded_lift_of_exact_read
    {Z P X F G L : Type*} [MeasurableSpace Z] [MeasurableSpace P] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {ζ : Measure Z} {μ : Measure P} {m : Measure X}
    {pos : Z → X} (hPos : MeasurableEmbedding pos) (hMP : MeasurePreserving pos ζ m)
    {p : Z → P} (hp : Measure.QuasiMeasurePreserving p ζ μ)
    (I : Z → F ≃ₗᵢ[ℝ] G) (r : L →L[ℝ] Lp F 2 μ)
    (hBound : ∀ a : Lp F 2 μ, eLpNorm (fun z => I z (a (p z))) 2 ζ ≤ eLpNorm a 2 μ)
    (hExists : ∀ f : L, ∃ w : Lp G 2 m,
      (fun z => w (pos z)) =ᵐ[ζ] fun z => I z (r f (p z))) :
    ∃ A : L →L[ℝ] Lp G 2 m, ∀ f : L,
      ‖A f‖ ≤ ‖r f‖ ∧
      ((fun z => A f (pos z)) =ᵐ[ζ] fun z => I z (r f (p z))) ∧
      ∀ a : Lp G 2 m, ((fun z => a (pos z)) =ᵐ[ζ] fun z => I z (r f (p z))) → A f = a := by
  classical
  choose a ha using hExists
  have hReflect {x y : Lp G 2 m} (h : (fun z => x (pos z)) =ᵐ[ζ] fun z => y (pos z)) :
      x = y := by
    apply Lp.ext
    have hh : (fun t : X => x t) =ᵐ[Measure.map pos ζ] (fun t : X => y t) :=
      hPos.ae_map_iff.mpr h
    exact (congrArg (fun ν : Measure X => (fun t : X => x t) =ᵐ[ν] fun t : X => y t)
      hMP.map_eq).mp hh
  let A : L →ₗ[ℝ] Lp G 2 m :=
    { toFun := a
      map_add' := by
        intro f g
        apply hReflect
        have hr : ∀ᵐ z ∂ζ, r (f+g) (p z) = r f (p z) + r g (p z) := by
          rw [map_add]
          exact hp.ae (Lp.coeFn_add (r f) (r g))
        filter_upwards [ha (f+g),ha f,ha g,hr,hMP.quasiMeasurePreserving.ae (Lp.coeFn_add (a f) (a g))]
          with z hfg hf hg hr hz
        change a (f+g) (pos z) = (a f + a g) (pos z)
        rw [hfg,hr,map_add,hz]
        exact congrArg₂ (· + ·) hf.symm hg.symm
      map_smul' := by
        intro c f
        apply hReflect
        have hr : ∀ᵐ z ∂ζ, r (c • f) (p z) = c • r f (p z) := by
          rw [map_smul]
          exact hp.ae (Lp.coeFn_smul c (r f))
        filter_upwards [ha (c • f),ha f,hr,hMP.quasiMeasurePreserving.ae (Lp.coeFn_smul c (a f))]
          with z hcf hf hr hz
        change a (c • f) (pos z) = (c • a f) (pos z)
        rw [hcf,hr,map_smul,hz]
        exact congrArg (fun x : G => c • x) hf.symm }
  have hNorm (f : L) : ‖a f‖ ≤ ‖r f‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    calc
      _ = eLpNorm (fun z => a f (pos z)) 2 ζ :=
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (a f)) hMP).symm
      _ = eLpNorm (fun z => I z (r f (p z))) 2 ζ := eLpNorm_congr_ae (ha f)
      _ ≤ _ := hBound (r f)
  let Ab := A.mkContinuous ‖r‖ (fun f => (hNorm f).trans (r.le_opNorm f))
  exact ⟨Ab,fun f => ⟨hNorm f,ha f,fun b hb => hReflect ((ha f).trans hb.symm)⟩⟩

run_cmd recordBoundary "ACTUAL_INCLUSION_PUSH_AND_UNIQUE_BOUNDED_QUOTIENT_LIFT"

private theorem flat_test_memLp_of_weighted {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set (Model 4)} (hW : IsOpen W)
    (ρ : Model 4 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρPos : ∀ x, 0 < ρ x)
    (Qstar Qflat : ((Model 4) → F) → (Model 4) → F)
    (hStar : ∀ a, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ W →
      ContinuousOn (Qstar a) W ∧ tsupport (Qstar a) ⊆ tsupport a)
    (hFormula : ∀ a, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ W →
      ∀ x ∈ W, Qstar a x = (ρ x)⁻¹ • Qflat (fun y => ρ y • a y) x)
    (v : Model 4 → F) (hv : ContDiff ℝ ∞ v) (hvC : HasCompactSupport v) (hvW : tsupport v ⊆ W) :
    MemLp (Qflat v) 2 ((volume : Measure (Model 4)).restrict W) := by
  let b (x : Model 4) := (ρ x)⁻¹ • v x
  have hb : ContDiff ℝ ∞ b := (hρ.inv fun x => (hρPos x).ne').smul hv
  have hbSupp : tsupport b ⊆ tsupport v := tsupport_smul_subset_right _ _
  have hbC : HasCompactSupport b := hvC.of_isClosed_subset (isClosed_tsupport _) hbSupp
  have hbW : tsupport b ⊆ W := hbSupp.trans hvW
  obtain ⟨hS,hSS⟩ := hStar b hb hbC hbW
  have hSC : Continuous (Qstar b) := continuous_of_tsupport fun x hx =>
    hS.continuousAt (hW.mem_nhds (hbW (hSS hx)))
  have hProduct : (fun x => ρ x • b x) = v := by
    funext x
    change ρ x • ((ρ x)⁻¹ • v x) = v x
    rw [smul_smul,mul_inv_cancel₀ (hρPos x).ne',one_smul]
  let v' (x : Model 4) := ρ x • Qstar b x
  have obs : HasCompactSupport (Qstar b) := hbC.of_isClosed_subset (isClosed_tsupport _) hSS
  have hv' : MemLp v' 2 ((volume : Measure (Model 4)).restrict W) :=
    (hρ.continuous.smul hSC).memLp_of_hasCompactSupport obs.smul_left
  have hAE : v' =ᵐ[((volume : Measure (Model 4)).restrict W)] Qflat v := by
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure (Model 4)))] with x hx
    change ρ x • Qstar b x = Qflat v x
    rw [hFormula b hb hbC hbW x hx,hProduct,smul_smul,mul_inv_cancel₀ (hρPos x).ne',one_smul]
  exact (memLp_congr_ae hAE).mp hv'

private def flatNormScale {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : Measure X}
    (R : Lp F 2 m →L[ℝ] Lp F 2 n) : ℝ := ‖R‖ + 1

private theorem flatNormScale_spec {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : Measure X}
    (R : Lp F 2 m →L[ℝ] Lp F 2 n) :
    0 < flatNormScale R ∧ ∀ a, ‖R a‖ ≤ flatNormScale R * ‖a‖ := by
  constructor
  · unfold flatNormScale
    positivity
  · intro a
    exact (R.le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg a))

private theorem equivariance_after_change_of_ae {X F G : Type*} [MeasurableSpace X]
    {m n : Measure X} (hm : m ≪ n) {φ : X → X} (hφ : MeasurePreserving φ m m)
    (I : F → G) {v a : X → G} {aSrc : X → F}
    (hva : v =ᵐ[m] a) (hinv : (fun x => I (aSrc (φ x))) =ᵐ[n] a)
    {vSrc : X → F} (hsrc : vSrc =ᵐ[m] aSrc) :
    (fun x => I (vSrc (φ x))) =ᵐ[m] v := by
  filter_upwards [hφ.quasiMeasurePreserving.ae hsrc,hm.ae_le hinv,hva] with x hp hi hv
  exact (congrArg I hp).trans (hi.trans hv.symm)


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_actual_axis_end_normal_map_supplies_one_bounded_flat_green_jet_input : literalOriginalJudgment.{u} := by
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
    ad0 adjFib tanFib AdjMap TanMap hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hPoint,hReadTime,hVol,hPhysical⟩ :=
    OriginalASDTheSameEndGreenValueHasFourJettedFullAxisSlots.the_same_original_physical_green_value_and_forcing_have_actual_full_axis_first_jets
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τFreq ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hComplexGreen,hRealGreen,hCover⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full,Local,hNorm,hFull,hLocal,?_⟩
  intro read u ustar
  refine ⟨hComplexGreen,hRealGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_B1315_CYLINDER_AND_ORIGINAL_GREEN_FIELDS")
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht x₀
  intro t₀ a b₀ ha hat htb base c k₀ R S₀ hk₀ hRpos hR hRS hCenter ell q₀ hq β hβ hCollar
  obtain ⟨δ₀,hδ,hWcompact,hWU,hAbove,hEndCover,hDeck,hSelected⟩ :=
    hCover hWeight hWeightPos s basePoint t₀ a b₀ ha hat htb base c k₀ R S₀
      hk₀ hRpos hR hRS hCenter ell q₀ hq β hβ hCollar
  let Wband : Set V4 := Metric.ball x₀ δ₀
  have hW : IsOpen Wband := Metric.isOpen_ball
  refine ⟨δ₀,?_⟩
  intro Wout
  refine ⟨hδ,hWcompact,hWU,hAbove,hEndCover,hDeck,?_⟩
  intro w hw hwPos hwRead Gamma iGamma hMaps IsActual hFromDeck hToDeck hFree ρ μW ZR p pos μZ avg dir EndA mi
  letI : Fintype Gamma := iGamma
  obtain ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,hPrimal,hEach⟩ :=
    hSelected w hw hwPos hwRead Gamma hMaps hFromDeck hToDeck hFree
  refine ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,?_⟩
  intro Pcover
  refine ⟨hPrimal,?_⟩
  intro flat Test delta Qflat act H
  let dens : V4 → ℝ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  obtain ⟨hDens,hDensPos,_,hDensity⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hGeom.metric.1 (S.metricData.surfaceMetrics s)
  obtain ⟨hAxisNull,_,hDeckPres,⟨cₗ,cᵤ,hLo,hLoTop,_,hLowerDensity,_⟩,_⟩ :=
    hDensity Gamma (fun h => by obtain ⟨k,hk,_⟩ := hFromDeck h; exact ⟨k,hk⟩)
      Wband hW hWcompact (fun h => (hMaps h).2)
  let ζ := μZ.restrict (pos ⁻¹' Wband)
  have hOffOpen : IsOpen off := original_off_axis_source_isOpen G ν Cb.chart
  have hPc : Continuous pc := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
      ((Set.ext_iff.mp (original_off_axis_source_eq ν Cb.chart) z.val).mp z.property).2
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (ASDGeometry.uniformizingMap_contMDiffAt G ν Cb.chart z.property.1 hn).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hZR : MeasurableSet (pc ⁻¹' region e) := (hOpen e).measurableSet.preimage hPc.measurable
  have hPosEmbed : MeasurableEmbedding pos :=
    (MeasurableEmbedding.subtype_coe hOffOpen.measurableSet).comp
      (MeasurableEmbedding.subtype_coe hZR)
  let AX : Set V4 := {x | ASDGeometry.normalProjection x = 0}
  have hOffW : Wband \ AX ⊆ range pos := by
    intro x hx
    have hxC := subset_closure hx.1
    have hxOff : x ∈ off :=
      (Set.ext_iff.mp (original_off_axis_source_eq ν Cb.chart) x).mpr ⟨hWU hxC,hx.2⟩
    let z : off := ⟨x,hxOff⟩
    exact ⟨⟨z,(hEndCover z hxC).1⟩,rfl⟩
  have hRange : ∀ᵐ x ∂flat, x ∈ range pos := by
    have hNoAxis : ∀ᵐ x ∂flat, x ∉ AX := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hAxisNull
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure V4)),hNoAxis] with x hx hnx
    exact hOffW ⟨hx,hnx⟩
  have hPosMP : MeasurePreserving pos ζ μW :=
    measure_preserving_chart_inclusion volume pos hPosEmbed hW.measurableSet
      hDens.continuous.measurable.ennreal_ofReal hRange
  have hFin : cₗ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hLo.ne'
  have hFlatLe : flat ≤ cₗ⁻¹ • μW := by
    intro B
    have hb := hLowerDensity B
    simp only [Measure.smul_apply,smul_eq_mul] at hb ⊢
    calc
      _ = cₗ⁻¹ * (cₗ * flat B) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hLo.ne' hLoTop,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (zero_le : (0 : ℝ≥0∞) ≤ cₗ⁻¹)
  have hFlatAC : flat ≪ μW := Measure.absolutelyContinuous_of_le_smul hFlatLe
  let Forget : Lp ad 2 μW →L[ℝ] H := Lp.LpToLpOfMeasureLeSMul hFin hFlatLe
  have hForget (a : Lp ad 2 μW) : (fun x : V4 => Forget a x) =ᵐ[flat] fun x => a x :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hFin hFlatLe a
  run_tac liftM (recordBoundary "B1281_SAME_NULL_AXIS_DENSITY_DECK_AND_FLAT_REPRESENTATIVES")
  obtain ⟨hPhysicalMP,hReadSupply⟩ :=
    OriginalASDEndColorsReadTheSameWeightedFullCoverFibers.the_same_actual_end_colors_pull_back_with_the_original_cover_density
      S hGeom s basePoint e (region e) (hOpen e) (fun q hq => (hRegion e q).mp hq)
  obtain ⟨I,hI,_,hIbound,_,_⟩ :=
    hReadSupply Gamma (fun h => (hMaps h).1) hFromDeck hToDeck hFree
  have hReadAgree (z : ZR) (v : Color) : Read z v = I z v := by
    obtain ⟨r,hr,_,hEq⟩ := (hRegion e (pc z.val)).mp z.property
    have hs : Function.Surjective (read (ASDGeometry.endPoint G e r hr)) := by
      obtain ⟨K,hK⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value S.bundle e r hr
      intro x
      obtain ⟨b,hb⟩ := K.surjective (idColor.symm x)
      refine ⟨b,?_⟩
      change idColor (originalActualAdjointEndCoefficient S.bundle e _ b) = x
      rw [hK b,hb,idColor.apply_symm_apply]
    have hsurj : Function.Surjective (read (pc z.val)) :=
      Eq.mp (congrArg (fun x : P => Function.Surjective (read x)) hEq) hs
    obtain ⟨a,ha⟩ := hsurj v
    exact (congrArg (Read z) ha).symm.trans
      ((hRead z a).trans ((hI z a).symm.trans (congrArg (I z) ha)))
  have hPhysicalQMP : Measure.QuasiMeasurePreserving p ζ (physVol e) :=
    (hPhysicalMP.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous).mono_right
      Measure.restrict_le_self.absolutelyContinuous
  have hBound (a : Lp Color 2 (physVol e)) :
      eLpNorm (fun z => Read z (a (p z))) 2 ζ ≤ eLpNorm a 2 (physVol e) := by
    have hSame : (fun z => Read z (a (p z))) = (fun z => I z (a (p z))) :=
      funext fun z => hReadAgree z (a (p z))
    rw [hSame]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hIbound a (Lp.memLp a)).2
  run_tac liftM (recordBoundary "B1278_SAME_SURJECTIVE_PHYSICAL_FIBER_AND_COLOR_CONTRACTION")
  let rValue (j : Fin 2) : L →L[ℝ] Lp Color 2 (physVol e) :=
    (Local j).comp (T0.restrictScalars ℝ)
  let rLoad (j : Fin 2) : L →L[ℝ] Lp Color 2 (physVol e) :=
    (Local j).comp (Bop.restrictScalars ℝ)
  have hWeightedValue (j : Fin 2) :=
    bounded_lift_of_exact_read hPosEmbed hPosMP hPhysicalQMP Read (rValue j) hBound (by
      intro f
      obtain ⟨uG,yG,hU,_,_⟩ := hEach f j
      exact ⟨uG,hU⟩)
  have hWeightedLoad (j : Fin 2) :=
    bounded_lift_of_exact_read hPosEmbed hPosMP hPhysicalQMP Read (rLoad j) hBound (by
      intro f
      obtain ⟨uG,yG,_,hY,_⟩ := hEach f j
      exact ⟨yG,hY⟩)
  choose Aw hAw using hWeightedValue
  choose Bw hBw using hWeightedLoad
  let Value (j : Fin 2) : L →L[ℝ] H := Forget.comp (Aw j)
  let Load (j : Fin 2) : L →L[ℝ] H := Forget.comp (Bw j)
  let Cflat : ℝ := flatNormScale Forget
  have hCflat : 0 < Cflat := (flatNormScale_spec Forget).1
  have hValueNorm (j : Fin 2) (f : L) : ‖Value j f‖ ≤ Cflat * ‖T0 f‖ := by
    have hLoc := (hNorm j (T0 f)).1.trans (hNorm j (T0 f)).2
    exact ((flatNormScale_spec Forget).2 (Aw j f)).trans
      (mul_le_mul_of_nonneg_left ((hAw j f).1.trans hLoc) hCflat.le)
  have hLoadNorm (j : Fin 2) (f : L) : ‖Load j f‖ ≤ Cflat * ‖Bop f‖ := by
    have hLoc := (hNorm j (Bop f)).1.trans (hNorm j (Bop f)).2
    exact ((flatNormScale_spec Forget).2 (Bw j f)).trans
      (mul_le_mul_of_nonneg_left ((hBw j f).1.trans hLoc) hCflat.le)
  run_tac liftM (recordBoundary "LITERAL_SAME_WEIGHTED_AND_FLAT_BOUNDED_VALUE_LOAD_MAPS")
  let Qstar (v : V4 → ad) (x : V4) := (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x
  have hTestMem (a : V4 → ad) (ha : Test a) : MemLp (Qflat a) 2 flat := by
    obtain ⟨uG,yG,_,_,_,_,hWt,_,_,hTestFormula,_,_⟩ := hEach (0 : L) (0 : Fin 2)
    exact flat_test_memLp_of_weighted hW dens hDens hDensPos Qstar Qflat
      (fun b h1 h2 h3 => ⟨(hWt b h1 h2 h3).1,(hWt b h1 h2 h3).2.1⟩)
      (fun b h1 h2 h3 => hTestFormula b ⟨h1,h2,h3⟩) a ha.1 ha.2.1 ha.2.2
  have hDeckInv (h : Gamma) (v : H) (a : Lp ad 2 μW)
      (hv : (fun x => v x) =ᵐ[flat] fun x => a x)
      (ha : act h (fun x => a x) =ᵐ[μW] fun x => a x) :
      act h (fun x => v x) =ᵐ[flat] fun x => v x := by
    have hi : MeasurePreserving (h.val.1.symm : V4 → V4) flat flat := (hDeckPres h⁻¹).2.1
    exact equivariance_after_change_of_ae hFlatAC hi h.val.2 hv ha hv
  let Green (j : Fin 2) (f : L) := ∀ a, Test a →
    (∫ x : V4, inner ℝ (Value j f x) (Qflat a x) ∂flat) =
      ∫ x : V4, inner ℝ (Load j f x) (a x) ∂flat
  let Jet (j : Fin 2) (f : L) (du : Fin 4 → H) := ∀ i a, Test a →
    (∫ x : V4, inner ℝ (du i x) (a x) ∂flat) =
      -(∫ x : V4, inner ℝ (Value j f x) (delta i a x) ∂flat)
  have hData (j : Fin 2) (f : L) :
      ((fun z : ZR => Value j f (pos z)) =ᵐ[ζ] fun z => Read z (Local j (T0 f) (p z))) ∧
      ((fun z : ZR => Load j f (pos z)) =ᵐ[ζ] fun z => Read z (Local j (Bop f) (p z))) ∧
      (∀ h : Gamma,
        act h (fun x => Value j f x) =ᵐ[flat] (fun x => Value j f x) ∧
        act h (fun x => Load j f x) =ᵐ[flat] (fun x => Load j f x)) ∧
      Green j f ∧ ∃ du : Fin 4 → H, Jet j f du := by
    obtain ⟨uG,yG,huG,hyG,_,hInv,_,_,_,_,hGreen,d,hD,hJet⟩ := hEach f j
    have huW : Aw j f = uG := (hAw j f).2.2 uG huG
    have hyW : Bw j f = yG := (hBw j f).2.2 yG hyG
    have hu : (fun x : V4 => Value j f x) =ᵐ[flat] fun x => uG x := by
      have h := hForget (Aw j f)
      change (fun x : V4 => Value j f x) =ᵐ[flat] fun x => Aw j f x at h
      rwa [huW] at h
    have hy : (fun x : V4 => Load j f x) =ᵐ[flat] fun x => yG x := by
      have h := hForget (Bw j f)
      change (fun x : V4 => Load j f x) =ᵐ[flat] fun x => Bw j f x at h
      rwa [hyW] at h
    have hff : μW ≪ flat := withDensity_absolutelyContinuous _ _
    have huPull : (fun z : ZR => Value j f (pos z)) =ᵐ[ζ] fun z => uG (pos z) :=
      hPosMP.quasiMeasurePreserving.ae_eq_comp (hff.ae_le hu)
    have hyPull : (fun z : ZR => Load j f (pos z)) =ᵐ[ζ] fun z => yG (pos z) :=
      hPosMP.quasiMeasurePreserving.ae_eq_comp (hff.ae_le hy)
    have huRead := huPull.trans huG
    have hyRead := hyPull.trans hyG
    refine ⟨huRead,hyRead,fun h => ⟨hDeckInv h _ uG hu (hInv h).1,
      hDeckInv h _ yG hy (hInv h).2⟩,?_,?_⟩
    · intro b hb
      calc
        _ = ∫ x : V4, inner ℝ (uG x) (Qflat b x) ∂flat :=
          integral_congr_ae (hu.mono fun x hx => congrArg (fun z => inner ℝ z (Qflat b x)) hx)
        _ = ∫ x : V4, inner ℝ (yG x) (b x) ∂flat := hGreen b hb
        _ = _ := integral_congr_ae (hy.symm.mono fun x hx => congrArg (fun z => inner ℝ z (b x)) hx)
    · let du (i : Fin 4) : H := (hD i).toLp (d i)
      refine ⟨du,?_⟩
      intro i b hb
      calc
        _ = ∫ x : V4, inner ℝ (d i x) (b x) ∂flat :=
          integral_congr_ae ((hD i).coeFn_toLp.mono fun x hx => congrArg (fun z => inner ℝ z (b x)) hx)
        _ = -(∫ x : V4, inner ℝ (uG x) (delta i b x) ∂flat) := hJet i b hb
        _ = _ := congrArg Neg.neg
          (integral_congr_ae (hu.symm.mono fun x hx => congrArg (fun z => inner ℝ z (delta i b x)) hx))
  run_tac liftM (recordBoundary "LITERAL_FLAT_GREEN_TEST_AND_ALL_FOUR_B1315_DERIVATIVES")
  have hBundle (j : Fin 2) :=
    OriginalASDExactFlatGreenInputsGiveOneBoundedLocalJetMap.the_same_flat_green_values_and_four_weak_derivatives_give_one_bounded_input.{0,0}
      ad L Wband hW (Value j) (Load j) Qflat hTestMem
      (fun f => (hData j f).2.2.2)
  choose Input hInput using hBundle
  refine ⟨Cflat,hCflat,Input,?_⟩
  intro j f v g du
  obtain ⟨hv,hg,hGreen,hJ⟩ := (hInput j).1 f
  change v = Value j f at hv
  change g = Load j f at hg
  obtain ⟨hU,hY,hInv,_,_⟩ := hData j f
  rw [hv,hg]
  exact ⟨hValueNorm j f,hLoadNorm j f,hU,hY,hInv,hGreen,hJ⟩





run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_actual_axis_end_normal_map_supplies_one_bounded_flat_green_jet_input

end KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndFlatGreenJetsAreOneBoundedInput
