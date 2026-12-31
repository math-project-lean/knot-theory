import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenValueHasItsArclengthRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndAxisChartHasOneBoundedCountableBranchCover
import KnotHolonomy.ProofExecution20261113.OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheSameEndGreenValueHasFourJettedFullAxisSlots

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1315:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d9a60d60c600_B1315_BOUNDARIES.log" .append fun out => do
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
                                  let Qstar := fun (v : V4 → ad) (x : V4) =>
                                    (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
                                  ∀ (f : L) (j : Fin 2), ∃ uG yG : Lp ad 2 μW,
                                    (fun z : ZR => uG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                                      (fun z : ZR => Read z (Local j (T0 f) (p z))) ∧
                                    (fun z : ZR => yG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                                      (fun z : ZR => Read z (Local j (Bop f) (p z))) ∧
                                    (∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                      HasCompactSupport (avg v) ∧ tsupport (avg v) ⊆ W ∧
                                      (∫ x : V4, inner ℝ (uG x) (Qstar (avg v) x) ∂μW) =
                                        ∫ x : V4, inner ℝ (yG x) (avg v x) ∂μW) ∧
                                    let act := fun (h : Gamma) (v : V4 → ad) x =>
                                      h.val.2 (v (h.val.1.symm x));
                                    (∀ h : Gamma,
                                      act h (fun x => uG x) =ᵐ[μW] (fun x => uG x) ∧
                                      act h (fun x => yG x) =ᵐ[μW] (fun x => yG x)) ∧
                                    (∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                      ContinuousOn (Qstar v) W ∧ tsupport (Qstar v) ⊆ tsupport v ∧
                                      Integrable (fun x => inner ℝ (uG x) (Qstar v x)) μW ∧
                                      Integrable (fun x => inner ℝ (yG x) (v x)) μW ∧
                                      (∫ x : V4, inner ℝ (uG x) (Qstar v x) ∂μW) =
                                        ∫ x : V4, inner ℝ (yG x) (v x) ∂μW) ∧
                                    let flat := (volume : Measure V4).restrict W;
                                    let Test := fun (v : V4 → ad) =>
                                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
                                    let delta := fun (i : Fin 4) (v : V4 → ad) x => fderiv ℝ v x (dir i);
                                    let Qflat := fun (v : V4 → ad) (x : V4) =>
                                      -(∑ j : Fin 4, ∑ i : Fin 4,
                                        delta j (delta i (fun y => (mi (gram y) i j) • v y)) x) -
                                      (∑ i : Fin 4, delta i (fun y => (lower i y).adjoint (v y)) x) +
                                      (zero x).adjoint (v x);
                                    MemLp (fun x : V4 => uG x) 2 flat ∧
                                    MemLp (fun x : V4 => yG x) 2 flat ∧
                                    (∀ v, Test v → ∀ x ∈ W, Qstar v x =
                                      (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x)⁻¹ •
                                        Qflat (fun y => originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) y • v y) x) ∧
                                    (∀ v, Test v →
                                      (∫ x : V4, inner ℝ (uG x) (Qflat v x) ∂flat) =
                                        ∫ x : V4, inner ℝ (yG x) (v x) ∂flat) ∧
                                    ∃ du : Fin 4 → V4 → ad,
                                      (∀ i, MemLp (du i) 2 flat) ∧
                                      (∀ i v, Test v →
                                        (∫ x : V4, inner ℝ (du i x) (v x) ∂flat) =
                                          -(∫ x : V4, inner ℝ (uG x) (delta i v x) ∂flat)))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem spatial_projection_norm (x : Model 4) :
    ‖(WithLp.toLp 2 (fun j : Fin 3 => x.ofLp j.succ) : Model 3)‖ ≤ ‖x‖ := by
  let z : Model 3 := WithLp.toLp 2 (fun j : Fin 3 => x.ofLp j.succ)
  change ‖z‖ ≤ ‖x‖
  have hs : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ]
    change (∑ j : Fin 3, (x.ofLp j.succ)^2) ≤
      (x.ofLp 0)^2 + ∑ j : Fin 3, (x.ofLp j.succ)^2
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg z,norm_nonneg x]

private theorem pull_ae_through_branch {A : Type*} {f g : Model 4 → A}
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
    (ho : IsOpen O) (hc : IsCompact (closure O)) (hs : closure O ⊆ e.source)
    (he : ContDiffOn ℝ ∞ (fun x : Model 4 => e x) e.source)
    (hei : ContDiffOn ℝ ∞ (fun x : Model 4 => e.symm x) e.target)
    (hfg : f =ᵐ[(volume : Measure (Model 4))] g) :
    (fun x => f (e x)) =ᵐ[(volume : Measure (Model 4)).restrict O] (fun x => g (e x)) := by
  obtain ⟨_,hJs,hJp,hMP,_⟩ :=
    OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets
      ℝ ℝ e O ho hc hs he hei (fun _ => 0) contDiffOn_const
  let dv := (volume : Measure (Model 4))
  let J := fun x : Model 4 => ENNReal.ofReal
    |LinearMap.det (fderiv ℝ (fun y : Model 4 => e y) x).toLinearMap|
  have hO : O ⊆ e.source := subset_closure.trans hs
  have hJMeas : AEMeasurable J (dv.restrict O) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hJs.continuousOn.mono hO)).aemeasurable
      ho.measurableSet
  have hJPos : ∀ᵐ x ∂(dv.restrict O), J x ≠ 0 := by
    filter_upwards [ae_restrict_mem ho.measurableSet (μ := dv)] with x hx
    exact (ENNReal.ofReal_pos.mpr (hJp x (hO hx))).ne'
  have hac := withDensity_absolutelyContinuous' hJMeas hJPos
  have hr : f =ᵐ[dv.restrict ((e : Model 4 → Model 4) '' O)] g :=
    hfg.filter_mono (Measure.restrict_le_self : dv.restrict ((e : Model 4 → Model 4) '' O) ≤ dv).absolutelyContinuous.ae_le
  have hp : ∀ᵐ x ∂(dv.restrict O), f (O.indicator (fun y : Model 4 => e y) x) =
      g (O.indicator (fun y : Model 4 => e y) x) := (hMP.quasiMeasurePreserving.ae hr).filter_mono hac.ae_le
  filter_upwards [hp,ae_restrict_mem ho.measurableSet (μ := dv)] with x hx hmem
  simpa only [indicator_of_mem hmem] using hx

private abbrev frame_derivative_norm_bound {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : Model 4 → F →L[ℝ] G) (x : Model 4) (D : ℝ) : Prop :=
  ‖fderiv ℝ A x‖ ≤ D

private theorem moving_frame_derivative_bound {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (sp : Model 4 → Model 3) (hsp : ∀ v, ‖sp v‖ ≤ ‖v‖)
    (M : F →L[ℝ] G) (hM : ‖M‖ ≤ 1) (T : Model 4 →L[ℝ] Model 4)
    (C : Model 3 →L[ℝ] F →L[ℝ] F) (B : Model 4 →L[ℝ] G →L[ℝ] G)
    (dM : Model 4 →L[ℝ] F →L[ℝ] G) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hT : ‖T‖ ≤ a) (hC : ‖C‖ ≤ b) (hB : ‖B‖ ≤ c)
    (hD : ∀ v, dM v = M.comp (C (sp (T v))) - (B v).comp M) :
    ‖dM‖ ≤ b * a + c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ b * a + c)
  intro v
  have hTv : ‖T v‖ ≤ a * ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
  have hCv : ‖C (sp (T v))‖ ≤ b * (a * ‖v‖) :=
    (C.le_opNorm _).trans (mul_le_mul hC ((hsp _).trans hTv) (norm_nonneg _) hb)
  have hBv : ‖B v‖ ≤ c * ‖v‖ :=
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  rw [hD v]
  calc
    _ ≤ ‖M.comp (C (sp (T v)))‖ + ‖(B v).comp M‖ := norm_sub_le _ _
    _ ≤ ‖M‖ * ‖C (sp (T v))‖ + ‖B v‖ * ‖M‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 * (b * (a * ‖v‖)) + (c * ‖v‖) * 1 :=
      add_le_add (mul_le_mul hM hCv (norm_nonneg _) zero_le_one)
        (mul_le_mul hBv hM (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))
    _ = (b * a + c) * ‖v‖ := by ring

run_cmd recordBoundary "TRUE_BRANCH_NULL_SETS_AND_UNIFORM_FRAME_CHAIN_BOUND"



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_physical_green_value_and_forcing_have_actual_full_axis_first_jets : literalOriginalJudgment.{u} := by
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
    OriginalASDSamePhysicalGreenValueHasItsArclengthRepresentative.the_same_two_Green_values_match_the_physical_arclength_jets_on_every_branch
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
  run_tac liftM (recordBoundary "SAME_ARCLENGTH_GREEN_AND_PHYSICAL_OUTPUTS")
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht x₀
  intro t₀ a b₀ ha hat htb base c k₀ R S₀ hk₀ hRpos hR hRS hCenter ell q₀ hq β hβ hCollar
  obtain ⟨hx₀,hAxis,_,_⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  obtain ⟨δ₀,Ksp,χ,hδ,hWcompact,hWU,_,_,_,_,_,hDeck,hEvery,_,hBranches⟩ :=
    OriginalASDActualEndAxisChartHasOneBoundedCountableBranchCover.the_native_axis_neighborhood_has_countably_many_true_metric_branches_with_one_uniform_bound
      S hGeom s e base c k₀ R hk₀ hRpos hR x₀ t₀ a b₀ ha hat htb hx₀ hAxis hCenter
  let Wband : Set V4 := Metric.ball x₀ δ₀
  have hW : IsOpen Wband := Metric.isOpen_ball
  have hAbove : ∀ x ∈ closure Wband, 1 < ht (Fcover x) := by
    intro x hx
    obtain ⟨y,t,_,hBand,hEq⟩ := hEvery x hx
    change Fcover x = endMap e (tubeMap Kb ((tubeArclengthSpatialChart Kb c).symm y),t) at hEq
    rw [hEq]
    change 1 < actualCompletedHeight disk
      (ASDGeometry.openEndMap (d := disk) e
        (tubeMap Kb ((tubeArclengthSpatialChart Kb c).symm y),t))
    rw [actualCompletedHeight_openEnd]
    exact ha.trans_le hBand.1
  have hEndCover : ∀ z : off, z.val ∈ closure Wband → pc z ∈ region e ∧ pc z ∈ ec.target := by
    intro z hz
    obtain ⟨y,t,_,hBand,hEq⟩ := hEvery z.val hz
    change Fcover z.val = endMap e (tubeMap Kb ((tubeArclengthSpatialChart Kb c).symm y),t) at hEq
    have hNot : endMap e (tubeMap Kb ((tubeArclengthSpatialChart Kb c).symm y),t) ∉
        range (Completion.surfaceMap disk) := by
      rw [← hEq]
      exact z.property.2
    refine ⟨(hRegion e (pc z)).mpr ⟨_,hNot,ha.trans_le hBand.1,?_⟩,?_⟩
    · apply Subtype.ext
      exact hEq.symm
    · change pc z ∈ (originalComplementAdaptedChart G Cb.chart basePoint).target
      rw [original_complement_adapted_chart_target]
      exact Cb.chart.chart.map_source z.property.1
  run_tac liftM (recordBoundary "ONE_B1307_BALL_ACTUAL_HEIGHT_AND_COMPLEMENT_TARGET")
  refine ⟨δ₀,?_⟩
  intro Wout
  refine ⟨hδ,hWcompact,hWU,hAbove,hEndCover,hDeck,?_⟩
  intro w hw hwPos hwRead Gamma iGamma hMaps IsActual hFromDeck hToDeck hFree
  intro ρ μW ZR p pos μZ avg dir EndA mi
  letI : Fintype Gamma := iGamma
  obtain ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,hPrimal,hEach⟩ :=
    hCover hWeight hWeightPos s basePoint Wband hW hWcompact hWU hAbove hEndCover
      w hw hwPos hwRead Gamma hMaps hFromDeck hToDeck hFree
  refine ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,?_⟩
  intro Pcover
  refine ⟨hPrimal,?_⟩
  intro Qstar f j
  obtain ⟨uG,yG,huG,hyG,hAvg,hInv,hWeighted,huFlat,hyFlat,hFormula,hGreen,hFrame⟩ := hEach f j
  refine ⟨uG,yG,huG,hyG,hAvg,?_⟩
  intro act
  refine ⟨hInv,hWeighted,?_⟩
  intro flat Test delta Qflat
  refine ⟨huFlat,hyFlat,hFormula,hGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_B1312_GREEN_VALUES_FRAME_AND_LITERAL_FLAT_TEST")
  obtain ⟨Ωp,χp,Kbranch,Uj,Pj,branch,τ,M,lo,hi,hΩp,hKp,hΩpc,hΩpAll,hχpc,hχps,hχone,
    hKbranch,hM,hlo,hHi,hDegree,hOpenCover,hPieceCover,hDisjoint,hP,hBranch,hDist,hMP,hSum⟩ :=
    hBranches
  obtain ⟨Cphys,hCphys,Aphys,hAphys,hReadA,hArc⟩ := hFrame
  obtain ⟨Garc,Carc,hGarc,hCarc,⟨Cbound,hCbound,hCnorm⟩,hGRead,hCut⟩ :=
    hArc ell q₀ hq β hβ S₀ hCollar base c R hRpos hR hRS
  obtain ⟨Uarc,Darc,hUm,hDm,hWeak,hLocalArc⟩ := hCut χp hχpc hχps
  let Sp := Model 3
  let sp (x : V4) : Sp := WithLp.toLp 2 (fun i : Fin 3 => x.ofLp i.succ)
  let Bframe (k : ℕ) (x : V4) : Color →L[ℝ] ad :=
    (Aphys x).comp (Garc (sp (branch k x))).adjoint
  have hLocal (k : ℕ) :
      ContDiffOn ℝ ∞ (Bframe k) (branch k).source ∧
      (∀ x ∈ (branch k).source, ‖Bframe k x‖ ≤ 1) ∧
      (∀ x ∈ (branch k).source, ∀ v : V4,
        fderiv ℝ (Bframe k) x v =
          (Bframe k x).comp (Carc (sp (branch k x))
            (sp (fderiv ℝ (fun y : V4 => branch k y) x v))) -
          (Cphys x v).comp (Bframe k x)) ∧
      (fun x : V4 => uG x) =ᵐ[(volume : Measure V4).restrict (Uj k)]
        (fun x => Bframe k x (Uarc (branch k x))) := by
    have hk := hBranch k
    have hOW : Uj k ⊆ Wband :=
      fun x hx => ((hk.2.2.1 (subset_closure hx)).2).1
    obtain ⟨hSmooth,hNorm,hDerivative,hAE⟩ :=
      hLocalArc (branch k) (τ k) (Uj k) hk.1 hk.2.1
        (fun x hx => (hk.2.2.1 hx).1) hOW (by
          intro x hx
          let xoff : off := ⟨x,hk.2.2.2.1 hx⟩
          refine ⟨xoff,rfl,?_⟩
          obtain ⟨_,hEq,_,hTime⟩ := hk.2.2.2.2.2.2.1 x hx
          let point : UnitS3 × Completion.PositiveTime :=
            ((FixedCone.regularCoveredParam Kb ν base
              ((tubeArclengthSpatialChart Kb c).symm (sp (branch k x)))).val,τ k x)
          have hBase : Fcover x = endMap e point := hEq
          have hNot : endMap e point ∉ range (Completion.surfaceMap disk) :=
            (congrArg (fun z => z ∉ range (Completion.surfaceMap disk)) hBase).mp xoff.property.2
          exact (hRegion e (pc xoff)).mpr ⟨point,hNot,hTime,by
            apply Subtype.ext
            exact hBase.symm⟩)
        hk.2.2.2.2.1 hk.2.2.2.2.2.1
        (fun x hx => by
          obtain ⟨hy,hF,htEq,htPos⟩ := hk.2.2.2.2.2.2.1 x hx
          exact ⟨hy,htPos,htEq,hF⟩)
        (fun x hx => hχone (subset_closure ((hk.2.2.2.2.2.2.2 x (subset_closure hx)).2)))
    exact ⟨hSmooth,hNorm,hDerivative,hAE⟩
  run_tac liftM (recordBoundary "ACTUAL_ARCLENGTH_CUTOFF_AND_ALL_SAME_BRANCH_FRAME_FORMULAS")
  have hCphysSmooth : ContDiffOn ℝ ∞ Cphys U := hCphys.1
  obtain ⟨Bbound,hBnorm⟩ :=
    hWcompact.exists_bound_of_continuousOn (hCphysSmooth.continuousOn.mono hWU)
  let D := Cbound * M + max 0 Bbound
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hBound (k : ℕ) (x : V4) (hx : x ∈ Uj k) :
      ENNReal.ofReal lo ≤ ENNReal.ofReal
          |LinearMap.det (fderiv ℝ (fun z : V4 => branch k z) x).toLinearMap| ∧
        ‖Bframe k x‖ ≤ 1 ∧
        frame_derivative_norm_bound (Bframe k) x D ∧
        ‖fderiv ℝ (fun z : V4 => branch k z) x‖ ≤ M := by
    have hK := hBranch k
    have hxS := (hK.2.2.1 (subset_closure hx)).1
    have hxW : x ∈ closure Wband :=
      subset_closure ((hK.2.2.1 (subset_closure hx)).2.1)
    have hn := (hLocal k).2.1 x hxS
    have ht := hDist k x hx
    refine ⟨ENNReal.ofReal_le_ofReal ht.2.2.1,hn,?_,ht.1⟩
    exact moving_frame_derivative_bound sp spatial_projection_norm _ hn _ _ _ _
      hM.le hCbound.le (le_max_left _ _) ht.1 (hCnorm _) ((hBnorm x hxW).trans (le_max_right _ _))
      ((hLocal k).2.2.1 x hxS)
  run_tac liftM (recordBoundary "ONE_UNIFORM_PHYSICAL_FRAME_BOUND_ON_THE_SAME_BALL")
  let dv := (volume : Measure V4)
  let uArcLp : Lp Color 2 dv := hUm.toLp Uarc
  let dArcLp (i : Fin 4) : Lp Color 2 dv := (hDm i).toLp (Darc i)
  have hUeq : (fun x => uArcLp x) =ᵐ[dv] Uarc := hUm.coeFn_toLp
  have hDeq (i : Fin 4) : (fun x => dArcLp i x) =ᵐ[dv] Darc i := (hDm i).coeFn_toLp
  have hWeakLp (i : Fin 4) (v : V4 → Color)
      (hv : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ univ) :
      (∫ x : V4, inner ℝ (dArcLp i x) (v x) ∂dv) =
        -(∫ x : V4, inner ℝ (uArcLp x) (fderiv ℝ v x (dir i)) ∂dv) := by
    have he₁ : (∫ x : V4, inner ℝ (dArcLp i x) (v x) ∂dv) =
        ∫ x : V4, inner ℝ (Darc i x) (v x) ∂dv :=
      integral_congr_ae ((hDeq i).mono fun x hx => congrArg (fun a => inner ℝ a (v x)) hx)
    have he₂ : (∫ x : V4, inner ℝ (uArcLp x) (fderiv ℝ v x (dir i)) ∂dv) =
        ∫ x : V4, inner ℝ (Uarc x) (fderiv ℝ v x (dir i)) ∂dv :=
      integral_congr_ae (hUeq.mono fun x hx => congrArg (fun a => inner ℝ a (fderiv ℝ v x (dir i))) hx)
    rw [he₁,he₂]
    exact hWeak v hv.1 hv.2.1 i
  have hSame (k : ℕ) : (fun x : V4 => uG x) =ᵐ[dv.restrict (Uj k)]
      (fun x => Bframe k x (uArcLp (branch k x))) := by
    have hk := hBranch k
    have he := pull_ae_through_branch (branch k) (Uj k) hk.1 hk.2.1
      (fun x hx => (hk.2.2.1 hx).1) hk.2.2.2.2.1 hk.2.2.2.2.2.1 hUeq
    exact ((hLocal k).2.2.2).trans (he.mono fun x hx => (congrArg (Bframe k x) hx).symm)
  obtain ⟨du,_,hDu,hUse,_⟩ :=
    OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets.uniform_actual_branch_transports_of_one_profile_give_four_full_axis_jets
      Color ad Wband hW Uj Pj branch Bframe hOpenCover hPieceCover hDisjoint
      (fun k => by
        have hk := hBranch k
        exact ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.2.1,hk.2.2.2.2.2.1,
          (hLocal k).1,(hP k).1,(hP k).2⟩)
      hMP lo M D _ hlo hM.le hD (ENNReal.natCast_ne_top _) hBound hSum
      uArcLp dArcLp hWeakLp (fun x => uG x) huFlat hSame
  run_tac liftM (recordBoundary "ACTUAL_FOUR_FULL_AXIS_WEAK_JETS_FOR_THE_SAME_U_G")
  exact ⟨du,hDu,hUse⟩





run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_physical_green_value_and_forcing_have_actual_full_axis_first_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDTheSameEndGreenValueHasFourJettedFullAxisSlots
