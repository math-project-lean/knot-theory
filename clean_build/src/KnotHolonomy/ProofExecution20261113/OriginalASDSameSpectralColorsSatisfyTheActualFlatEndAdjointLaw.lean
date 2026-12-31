import KnotHolonomy.ProofExecution20261113.OriginalASDSameDensityEndGreenHoldsForEveryActualCoverTest
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReciprocalCoverOperatorIsItsDensityFormalAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1300:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ec14da71441e_B1300_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 32000000 in
set_option synthInstance.maxHeartbeats 480000 in
theorem the_same_two_physical_spectral_colors_satisfy_the_original_flat_end_adjoint_law :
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
                    ∀ (W : Set V4), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                      (∀ x ∈ closure W, 1 < ht (F x)) →
                      (∀ z : off, z.val ∈ closure W → pc z ∈ region e ∧ pc z ∈ ec.target) →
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
                            ∀ v, Test v →
                              (∫ x : V4, inner ℝ (uG x) (Qflat v x) ∂flat) =
                                ∫ x : V4, inner ℝ (yG x) (v x) ∂flat) := by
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
    OriginalASDSameDensityEndGreenHoldsForEveryActualCoverTest.the_same_density_weighted_end_green_law_accepts_every_smooth_compact_test
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hComplexGreen,hRealGreen,hCover⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full,Local,hNorm,hFull,hLocal,?_⟩
  intro read u ustar
  refine ⟨hComplexGreen,hRealGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_B1282_CYLINDER_LOCAL_FULL_AND_BOTH_GREEN_LAWS")
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht
    Wband hW hWcompact hWU hAbove hEndCover w hw hwPos hwRead
    Gamma iGamma hMaps IsActual hFromDeck hToDeck hFree ρ μW ZR p pos μZ avg dir EndA mi
  letI : Fintype Gamma := iGamma
  obtain ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,hPrimal,hEach⟩ :=
    hCover hWeight hWeightPos s basePoint Wband hW hWcompact hWU hAbove hEndCover
      w hw hwPos hwRead Gamma hMaps hFromDeck hToDeck hFree
  refine ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,?_⟩
  intro Pcover
  refine ⟨hPrimal,?_⟩
  intro Qstar
  run_tac liftM (recordBoundary "SAME_READ_GRAM_LOWER_ZERO_AND_RECIPROCAL_OPERATOR")
  have hPrimalForward (T : ASDAdjoint.CovariantTensor S.bundle 0) (v : V4 → ad)
      (hT : CovariantSobolev.SmoothTensor ad T) (hv : ContDiffOn ℝ ∞ v U)
      (hReadV : ∀ z : off, v z.val = Cb.fiberIsometry z (T (pc z) 0)) (z : off) :
      Pcover v z.val = Cb.fiberIsometry z ((φ (pc z))⁻¹ • Δ (fun y => φ y • T y) (pc z) 0) :=
    (hPrimal T v hT hv hReadV z).symm
  have hCoverMaps (h : Gamma) : MapsTo (h.val.1 : V4 → V4) U U := (hMaps h).1
  obtain ⟨_,hDensity⟩ :=
    OriginalASDSameReciprocalCoverOperatorIsItsDensityFormalAdjoint.the_same_reciprocal_green_test_has_the_actual_flat_formal_adjoint_formula
      S hGeom s hAdj hTan hWeight hWeightPos Gamma hCoverMaps hFromDeck hToDeck hFree
      gram lower zero hGram hGPos hLower hZero hPrimalForward
  have hTarget (z : off) (hz : z.val ∈ Wband) : pc z ∈ ec.target :=
    (hEndCover z (subset_closure hz)).2
  obtain ⟨hAdjointFormula,hCompare⟩ :=
    (hDensity w hw hwPos hwRead basePoint).2 Wband hW hWcompact hWU hTarget
  run_tac liftM (recordBoundary "B1287_ON_THE_SAME_WEIGHT_AND_ACTUAL_OFF_AXIS_CHART")
  intro f j
  obtain ⟨uG,yG,huG,hyG,hAvg,hInv,hWeighted⟩ := hEach f j
  refine ⟨uG,yG,huG,hyG,hAvg,?_⟩
  intro act
  refine ⟨hInv,hWeighted,?_⟩
  obtain ⟨huFlat,hyFlat,hIff⟩ :=
    hCompare (fun x => uG x) (fun x => yG x) (Lp.memLp uG) (Lp.memLp yG)
  refine ⟨huFlat,hyFlat,hAdjointFormula,hIff.mp ?_⟩
  intro v hv
  exact (hWeighted v hv.1 hv.2.1 hv.2.2).2.2.2.2

run_cmd recordBoundary "SAME_TWO_ORDINARY_L2_VALUES_AND_EXACT_FLAT_GREEN"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw
