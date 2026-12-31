import KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndFlatGreenJetsAreOneBoundedInput
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGreenSolutionHasItsNativeLocalizedH2Return
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisPatchReturnsTheExactPhysicalEndValue

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1334:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_240884dd51f5_B1334_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
                   let μp := (S.measure : Measure P);
                   let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
                   let H0 := Lp Z0 2 μp;
                   let EndColor := Lp Color 2 (physVol e);
                   let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                   let zeroRead := fun (a : Tensor) (q : P) =>
                     CFCMetricReadout.originalTensorReadout (V := adjFib) (p := 0)
                       ad0 g q ASDDomains.coefficientBasis (a q);
                   let Jet := ASDDomains.JetSpace μp 0 2;
                   let Native := ASDDomains.SobolevJetSet S.bundle J S.atlas g μp Aref Dref 0 2;
                   ∀ (ColorFrame : ∀ q : region e, Z0 ≃ₗᵢ[ℝ] Color) (Extend : EndColor →ₗᵢ[ℝ] H0),
                     (∀ (q : region e) (a : Tensor),
                       ColorFrame q (zeroRead a q.val) = idColor
                         (originalActualAdjointEndCoefficient S.bundle e q.val (a q.val 0))) →
                     (∀ h : EndColor, (fun q : P => Extend h q) =ᵐ[μp]
                       fun q => @dite Z0 (q ∈ region e) (Classical.propDecidable _)
                         (fun hq => (ColorFrame ⟨q,hq⟩).symm (h ⟨q,hq⟩)) (fun _ => 0)) →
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
                               ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                                 ∃ (r R₁ : ℝ) (χ η : V4 → ℝ),
                                   let Q := Metric.closedBall x₀ R₁;
                                   let Phys := {q : P | q.val ∈ F '' Q};
                                   let Wide := F '' (U ∩ interior {x : V4 | χ x = 1});
                                   0 < r ∧ r < R₁ ∧ Q ⊆ W ∧ IsCompact Q ∧
                                   ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
                                   (∀ x ∈ Metric.ball x₀ r, χ x = 1) ∧
                                   tsupport χ ⊆ interior {x : V4 | η x = 1} ∧
                                   tsupport χ ⊆ interior Q ∧ tsupport η ⊆ interior Q ∧
                                   (∀ (k : ℤ) (x : V4),
                                     χ (ASDAdjoint.deckCoordinates ν k x) = χ x ∧
                                     η (ASDAdjoint.deckCoordinates ν k x) = η x) ∧
                                   IsClosed Phys ∧ Phys ⊆ region e ∧
                                   IsOpen Wide ∧ F x₀ ∈ Wide ∧ Wide ⊆ F '' Q ∧
                                   ∃ (Cut bump : M → ℝ) (Plate Ksupp : Set M),
                                     Continuous Cut ∧ HasCompactSupport Cut ∧ tsupport Cut ⊆ F '' Q ∧
                                     (∀ x ∈ U, Cut (F x) = χ x) ∧
                                     (∀ x ∈ Wide, Cut x = 1) ∧
                                     IsOpen Plate ∧ F x₀ ∈ Plate ∧ Plate ⊆ Ksupp ∧
                                     IsCompact Ksupp ∧ Ksupp ⊆ Wide ∧
                                     Continuous bump ∧ HasCompactSupport bump ∧
                                     (∀ p : M, bump p ∈ Icc (0 : ℝ) 1) ∧
                                     (∀ p ∈ Plate, bump p = 1) ∧ tsupport bump ⊆ Ksupp ∧
                                     ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => bump p.val) ∧
                                     (∀ t : Completion.Surface disk,
                                       let C := S.atlas.charts t;
                                       let Ut := ASDGeometry.uniformizingSource G ν C.chart;
                                       let Ft := ASDGeometry.uniformizingMap G ν C.chart;
                                       ContDiffOn ℝ ∞ (bump ∘ Ft) Ut ∧
                                       ∀ k : ℤ,
                                         Set.EqOn ((bump ∘ Ft) ∘ ASDAdjoint.deckCoordinates ν k)
                                           (bump ∘ Ft) Ut) ∧
                                     ∃ Return : Fin 2 → L →L[ℝ] X,
                                       (∀ (j : Fin 2) (f : L),
                                         ∃ core : ℕ → Core,
                                           (∀ n (p : P), p ∉ Phys → (core n).val.val p = 0) ∧
                                           Tendsto (fun n => ASDDomains.jetMap S.bundle J S.atlas g μp
                                             Aref Dref 0 2 (core n)) atTop (𝓝 (Return j f).val)) ∧
                                       (∀ (j : Fin 2) (f : L),
                                         (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[μp]
                                           fun p => Cut p.val • Extend (Local j (T0 f)) p) ∧
                                       (∀ (j : Fin 2) (f : L),
                                         (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[
                                           μp.restrict {p : P | p.val ∈ Wide}]
                                           fun p => Extend (Local j (T0 f)) p) ∧
                                       ∀ (j : Fin 2) (f : L) (k : Fin 3),
                                         (fun p : P => (Return j f).val.ofLp k p) =ᵐ[μp.restrict Physᶜ]
                                           fun _ => 0)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev E4 := Model 4

private def radialCut (center : E4) (r R : ℝ) (z : E4) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖z - center‖ ^ 2) / (R ^ 2 - r ^ 2))

private theorem radialCut_smooth (center : E4) (r R : ℝ) :
    ContDiff ℝ ∞ (radialCut center r R) := by
  have hSub : ContDiff ℝ ∞ (fun z : E4 => z - center) := contDiff_id.sub contDiff_const
  have hNorm : ContDiff ℝ ∞ (fun z : E4 => ‖z - center‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hSub
  have hArg : ContDiff ℝ ∞ (fun z : E4 => (R ^ 2 - ‖z - center‖ ^ 2) / (R ^ 2 - r ^ 2)) :=
    (contDiff_const.sub hNorm).div_const _
  exact Real.smoothTransition.contDiff.comp hArg

private theorem radialCut_range (center z : E4) (r R : ℝ) :
    radialCut center r R z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem radial_den_pos {r R : ℝ} (hr : 0 ≤ r) (h : r < R) : 0 < R ^ 2 - r ^ 2 :=
  sub_pos.mpr ((sq_lt_sq₀ hr (hr.trans h.le)).2 h)

private theorem radialCut_one {center z : E4} {r R : ℝ} (hr : 0 ≤ r) (h : r < R)
    (hz : z ∈ Metric.closedBall center r) : radialCut center r R z = 1 := by
  have hd : ‖z - center‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hs := (sq_le_sq₀ (norm_nonneg (z - center)) hr).2 hd
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div (radial_den_pos hr h)).2
  linarith

private theorem radialCut_support (center : E4) {r R : ℝ} (hr : 0 ≤ r) (h : r < R) :
    tsupport (radialCut center r R) ⊆ Metric.closedBall center R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra habs
  have hd : R < ‖z - center‖ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using habs
  have hs := (sq_le_sq₀ (hr.trans h.le) (norm_nonneg (z - center))).2 hd.le
  exact hz (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (radial_den_pos hr h).le))

private theorem centered_norm (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (z : E4) : ‖D z - center‖ = ‖z - center‖ := by
  calc
    ‖D z - center‖ = ‖D z - D center‖ := congrArg (fun x : E4 => ‖D z - x‖) h.symm
    _ = ‖D (z - center)‖ := by rw [map_sub]
    _ = ‖z - center‖ := D.norm_map _

private theorem radialCut_invariant (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (r R : ℝ) (z : E4) : radialCut center r R (D z) = radialCut center r R z := by
  unfold radialCut
  rw [centered_norm D h]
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

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_axis_end_patch_has_its_actual_native_h2_return_and_inner_partition_bump : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
    OriginalASDSingularEndFlatGreenJetsAreOneBoundedInput.the_same_actual_axis_end_normal_map_supplies_one_bounded_flat_green_jet_input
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
  intro μp Z0 H0 EndColor Tensor zeroRead Jet Native ColorFrame Extend hFrame hExtend
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht x₀
  intro t₀ a b₀ ha hat htb base c k₀ R S₀ hk₀ hRpos hR hRS hCenter ell q₀ hq β hβ hCollar
  obtain ⟨δ₀,hδ,hWcompact,hWU,hAbove,hEndCover,hDeck,hSelected⟩ :=
    hCover hWeight hWeightPos s basePoint t₀ a b₀ ha hat htb base c k₀ R S₀
      hk₀ hRpos hR hRS hCenter ell q₀ hq β hβ hCollar
  refine ⟨δ₀,?_⟩
  intro Wband
  refine ⟨hδ,hWcompact,hWU,hAbove,hEndCover,hDeck,?_⟩
  intro w hw hwPos hwRead X hX
  have hW : IsOpen Wband := Metric.isOpen_ball
  have hxW : x₀ ∈ Wband := Metric.mem_ball_self hδ
  have hWsub : Wband ⊆ U := subset_closure.trans hWU
  obtain ⟨hxU,hAxis,hAxisCenter,Gamma,iGamma,hFromDeck,hToDeck,hCenterDeck,hFree,hBallDeck⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  letI : Fintype Gamma := iGamma
  have hMaps (h : Gamma) : MapsTo (h.val.1 : V4 → V4) U U ∧
      MapsTo (h.val.1 : V4 → V4) Wband Wband := by
    obtain ⟨k,hk,_⟩ := hFromDeck h
    exact ⟨(hCenterDeck h).2,hDeck h.val.1 k hk⟩
  have hLoc := hSelected w hw hwPos hwRead Gamma hMaps hFromDeck hToDeck hFree
  dsimp only at hLoc
  obtain ⟨EndRead,gram,lower,zero,hRead,hGram,hGramPos,hLower,hZero,_,Cflat,_,Input,hInput⟩ :=
    hLoc
  run_tac liftM (recordBoundary "SAME_FINITE_DECK_AND_B1336_BOUNDED_FLAT_INPUT")
  obtain ⟨r,R₁,χ,η,hr,hrR,hQc,hQW,hχ,hη,hχOne,hχeta,hχQ,hηQ,hInvariant,Read,Restore,
      hReadCore,hCore,hReadValue⟩ :=
    OriginalASDPhysicalGreenSolutionHasItsNativeLocalizedH2Return.the_same_weak_solution_returns_with_original_native_second_order_jets
      S hGeom hAdj hTan s basePoint Wband hW hxW hWsub X hX gram lower zero
      (hGram.mono hWsub) (fun x hx => hGramPos x (hWsub hx))
      (fun i => (hLower i).mono hWsub) (hZero.mono hWsub)
  let Q : Set V4 := Metric.closedBall x₀ R₁
  let Phys : Set P := {p | p.val ∈ Fcover '' Q}
  let Wide : Set M := Fcover '' (U ∩ interior {z : V4 | χ z = 1})
  let flat : Measure V4 := (volume : Measure V4).restrict Wband
  let mQ : Measure V4 := (volume : Measure V4).restrict Q
  have hQU : Q ⊆ U := hQW.trans hWsub
  have hR₁ : 0 < R₁ := hr.trans hrR
  obtain ⟨hNormal,_,_,hDeckFiber,_⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hGeom.metric.1
  have hContF : ContinuousOn Fcover U :=
    Cb.chart.chart.continuousOn.comp hNormal.continuousOn (fun _ hz => hz)
  have hClosedImage : IsClosed (Fcover '' Q) := (hQc.image_of_continuousOn (hContF.mono hQU)).isClosed
  have hPhys : IsClosed Phys := hClosedImage.preimage continuous_subtype_val
  have hImage (q : P) (hq : q ∈ Phys) : q ∈ region e ∧ q ∈ ec.target := by
    obtain ⟨x,hx,hEq⟩ := hq
    have hxOff : x ∈ off := ⟨hQU hx,fun hxBad => q.property (hEq ▸ hxBad)⟩
    let z : off := ⟨x,hxOff⟩
    have hz : pc z = q := Subtype.ext hEq
    rw [← hz]
    exact hEndCover z (subset_closure (hQW hx))
  have hSaturated (z : off) : pc z ∈ Phys ↔ z.val ∈ Q := by
    constructor
    · rintro ⟨x,hx,hEq⟩
      have hxz : ASDGeometry.normalUniformizingCoordinates ν z.val =
          ASDGeometry.normalUniformizingCoordinates ν x :=
        Cb.chart.chart.injOn z.property.1 (hQU hx) hEq.symm
      obtain ⟨k,hk⟩ := (hDeckFiber x z.val).1 hxz
      obtain ⟨h,hh,_⟩ := hToDeck k
      rw [hk,← hh]
      exact ((hBallDeck R₁ hR₁).2 h).1 hx
    · intro hz
      exact ⟨z.val,hz,rfl⟩
  let hRet (j : Fin 2) : L →L[ℝ] X := Restore.comp (Input j)
  have hDeckQ (j : Fin 2) (f : L) (k : ℤ) :
      (fun x : V4 => (Input j f).1 (ASDAdjoint.deckCoordinates ν k x)) =ᵐ[mQ]
        fun x => Cb.isotropy k ((Input j f).1 x) := by
    obtain ⟨h,hx,hv⟩ := hToDeck k
    have hInv := (hInput j f).2.2.2.2.1 h⁻¹
    have hCov := (Measure.restrict_mono hQW le_rfl).absolutelyContinuous.ae_le hInv.1
    filter_upwards [hCov] with x hEq
    change (h⁻¹).val.2 ((Input j f).1 ((h⁻¹).val.1.symm x)) = (Input j f).1 x at hEq
    have hActual : h.val.2.symm ((Input j f).1 (h.val.1 x)) = (Input j f).1 x := by
      simpa only [Subgroup.coe_inv,Prod.fst_inv,Prod.snd_inv,LinearIsometryEquiv.inv_def,
        LinearIsometryEquiv.symm_symm] using hEq
    rw [← hx,← hv]
    exact (h.val.2.symm_apply_eq.mp hActual)
  have hRestore (j : Fin 2) (f : L) :
      (fun z : V4 => (Read (hRet j f)).1 z) =ᵐ[mQ]
        fun z => ContinuousMultilinearMap.uncurry0 ℝ V4 (χ z • (Input j f).1 z) := by
    apply hReadValue (Input j f).1 (Input j f).2.1 (Input j f).2.2
    · exact hDeckQ j f
    · exact (hInput j f).2.2.2.2.2.1
    · exact (hInput j f).2.2.2.2.2.2
  have hSupportCore (j : Fin 2) (f : L) : ∃ core : ℕ → Core,
      (∀ n (p : P), p ∉ Phys → (core n).val.val p = 0) ∧
      Tendsto (fun n => ASDDomains.jetMap S.bundle J S.atlas g μp Aref Dref 0 2 (core n))
        atTop (𝓝 (hRet j f).val) := hCore (Input j f).1 (Input j f).2.1 (Input j f).2.2
  run_tac liftM (recordBoundary "SAME_B1310_RESTORE_AND_SATURATED_PHYSICAL_COMPACT_SET")

  obtain ⟨v₀,hv₀,hInv₀,hDescend⟩ :=
    OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient.same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts
      S hGeom s
  have hχsub := hχQ.trans interior_subset
  have hηsub := hηQ.trans interior_subset
  obtain ⟨_,_,_,_,_,CutPos,hPosCont,hPosCompact,hPosSupp,_,_,hPosVal,_,_,_⟩ :=
    hDescend Q hQc hQU (η + χ) (hη.add hχ)
      ((tsupport_add η χ).trans (union_subset hηsub hχsub))
      (fun k x => by simp only [Pi.add_apply,(hInvariant k x).1,(hInvariant k x).2])
  obtain ⟨_,_,_,_,_,CutNeg,hNegCont,hNegCompact,hNegSupp,_,_,hNegVal,_,_,_⟩ :=
    hDescend Q hQc hQU (η - χ) (hη.sub hχ)
      ((tsupport_sub η χ).trans (union_subset hηsub hχsub))
      (fun k x => by simp only [Pi.sub_apply,(hInvariant k x).1,(hInvariant k x).2])
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hWide,_,_⟩ :=
    hDescend Q hQc hQU χ hχ hχsub (fun k x => (hInvariant k x).1)
  let Cut : M → ℝ := fun p => (CutPos p - CutNeg p) / 4
  have hCutCont : Continuous Cut := (hPosCont.sub hNegCont).div_const _
  have hPosImage : tsupport CutPos ⊆ Fcover '' Q := hPosSupp.trans (image_mono
    ((tsupport_add η χ).trans (union_subset hηsub hχsub)))
  have hNegImage : tsupport CutNeg ⊆ Fcover '' Q := hNegSupp.trans (image_mono
    ((tsupport_sub η χ).trans (union_subset hηsub hχsub)))
  have hCutSupp : tsupport Cut ⊆ Fcover '' Q := by
    apply closure_minimal _ hClosedImage
    intro p hp
    by_contra hOut
    have hp0 : CutPos p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hOut (hPosImage h))
    have hn0 : CutNeg p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hOut (hNegImage h))
    exact (Function.mem_support.mp hp) (by simp only [Cut,hp0,hn0,sub_self,zero_div])
  have hCutCompact : HasCompactSupport Cut :=
    (hQc.image_of_continuousOn (hContF.mono hQU)).of_isClosed_subset (isClosed_tsupport Cut) hCutSupp
  have hCutValue (x : V4) (hx : x ∈ U) : Cut (Fcover x) = χ x := by
    change (CutPos (Fcover x) - CutNeg (Fcover x)) / 4 = χ x
    rw [hPosVal x hx,hNegVal x hx]
    change ((η x + χ x)^2 - (η x - χ x)^2) / 4 = χ x
    by_cases h : x ∈ tsupport χ
    · have h1 : η x = 1 := interior_subset (s := {z : V4 | η z = 1}) (hχeta h)
      rw [h1]
      ring
    · have h0 := image_eq_zero_of_notMem_tsupport h
      simp [h0]
  have hWideIn : Wide ⊆ Fcover '' Q := by
    rintro _ ⟨x,hx,rfl⟩
    have h1 : χ x = 1 := interior_subset (s := {z : V4 | χ z = 1}) hx.2
    exact ⟨x,hχsub (subset_tsupport χ (by simp [Function.mem_support,h1])),rfl⟩
  have hWideCenter : Fcover x₀ ∈ Wide := by
    refine ⟨x₀,⟨hxU,?_⟩,rfl⟩
    exact interior_mono (fun x hx => hχOne x hx)
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr)
  have hCutOne (p : M) (hp : p ∈ Wide) : Cut p = 1 := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact (hCutValue x hx.1).trans (interior_subset (s := {z : V4 | χ z = 1}) hx.2)
  let Qsmall := Metric.closedBall x₀ (r / 2)
  let Small : V4 → ℝ := radialCut x₀ (r / 4) (r / 2)
  have hIn : 0 ≤ r / 4 := by positivity
  have hRadii : r / 4 < r / 2 := by linarith
  have hSmallQ : Qsmall ⊆ Q := Metric.closedBall_subset_closedBall (by linarith)
  have hSmallU : Qsmall ⊆ U := hSmallQ.trans hQU
  have hSmallC : IsCompact Qsmall := isCompact_closedBall _ _
  have hSmallDiff : ContDiff ℝ ∞ Small := radialCut_smooth _ _ _
  have hSmallSupp : tsupport Small ⊆ Qsmall := radialCut_support _ hIn hRadii
  have hSmallInv (k : ℤ) (z : V4) : Small (ASDAdjoint.deckCoordinates ν k z) = Small z := by
    obtain ⟨h,hh,_⟩ := hToDeck k
    rw [← hh]
    exact radialCut_invariant h.val.1 (hCenterDeck h).1 _ _ z
  obtain ⟨_,hPhiSmooth,_,_,_,bump,hBcont,hBcomp,hBsupp,hBnonneg,hBphys,hBval,hPlate,hBone,hBnative⟩ :=
    hDescend Qsmall hSmallC hSmallU Small hSmallDiff hSmallSupp hSmallInv
  let Plate : Set M := Fcover '' (U ∩ interior {z : V4 | Small z = 1})
  let Ksupp : Set M := Fcover '' Qsmall
  have hPlateCenter : Fcover x₀ ∈ Plate := by
    refine ⟨x₀,⟨hxU,?_⟩,rfl⟩
    apply interior_mono (t := {z : V4 | Small z = 1}) (s := Metric.ball x₀ (r/4))
    · exact fun z hz => radialCut_one hIn hRadii (Metric.ball_subset_closedBall hz)
    · rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self (by linarith)
  have hPlateIn : Plate ⊆ Ksupp := by
    rintro _ ⟨z,hz,rfl⟩
    have h1 : Small z = 1 := interior_subset (s := {z : V4 | Small z = 1}) hz.2
    exact ⟨z,hSmallSupp (subset_tsupport Small (by simp [Function.mem_support,h1])),rfl⟩
  have hKcomp : IsCompact Ksupp := hSmallC.image_of_continuousOn (hContF.mono hSmallU)
  have hKWide : Ksupp ⊆ Wide := by
    rintro _ ⟨z,hz,rfl⟩
    have hzr : z ∈ Metric.ball x₀ r := Metric.closedBall_subset_ball (by linarith) hz
    exact ⟨z,⟨hSmallU hz,
      interior_mono (fun x hx => hχOne x hx) (by rw [Metric.isOpen_ball.interior_eq]; exact hzr)⟩,rfl⟩
  have hBSupp : tsupport bump ⊆ Ksupp := hBsupp.trans (image_mono hSmallSupp)
  have hBbounds (p : M) : bump p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨hBnonneg p,?_⟩
    by_cases h : p ∈ Ksupp
    · obtain ⟨z,hz,rfl⟩ := h
      rw [hBval z (hSmallU hz)]
      have h := radialCut_range x₀ z (r / 4) (r / 2)
      exact pow_le_one₀ h.1 h.2
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => h (hBSupp ht))]
      norm_num
  have hBsmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => bump p.val) :=
    by
      convert hPhiSmooth using 1
      exact funext hBphys
  have hBcharts (t : Completion.Surface disk) :
      let C := S.atlas.charts t
      let Ut := ASDGeometry.uniformizingSource G ν C.chart
      let Ft := ASDGeometry.uniformizingMap G ν C.chart
      ContDiffOn ℝ ∞ (bump ∘ Ft) Ut ∧ ∀ k : ℤ,
        Set.EqOn ((bump ∘ Ft) ∘ ASDAdjoint.deckCoordinates ν k) (bump ∘ Ft) Ut := by
    obtain ⟨ft,ht,_,_,_,_,hEq⟩ := hBnative t
    exact ⟨ht.congr hEq.symm,fun k z hz => by
      change bump (ASDGeometry.uniformizingMap G ν (S.atlas.charts t).chart
        (ASDAdjoint.deckCoordinates ν k z)) =
        bump (ASDGeometry.uniformizingMap G ν (S.atlas.charts t).chart z)
      have hn := (hDeckFiber z (ASDAdjoint.deckCoordinates ν k z)).2 ⟨k,rfl⟩
      exact congrArg (bump ∘ (S.atlas.charts t).chart.chart) hn⟩
  run_tac liftM (recordBoundary "ACTUAL_AMBIENT_CUT_AND_SMALLER_RADIAL_PARTITION_BUMP")
  obtain ⟨Change,hChange,hReadNative⟩ :=
    OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet.the_same_full_cover_h2_read_identifies_the_exact_completed_physical_zero_jet
      S hGeom hGeom.metric.1 s basePoint Q hQc hQU (fun p hp => (hImage p hp).2) hSaturated
  have hReadIff := (hReadNative X hX Read (fun a x hx θ hθ hval =>
    (hReadCore a x hx θ hθ hval).1)).2
  let rho : V4 → ℝ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let ρ : V4 → ℝ≥0∞ := fun x => ENNReal.ofReal (rho x)
  let μW := flat.withDensity ρ
  let ZR := {z : off // pc z ∈ region e}
  let p := fun z : ZR => (⟨pc z.val,z.property⟩ : region e)
  let pos := fun z : ZR => z.val.val
  let μZ := ((volume : Measure V4).comap pos).withDensity (ρ ∘ pos)
  let ζ := μZ.restrict (pos ⁻¹' Wband)
  let inc : off → V4 := Subtype.val
  let mOff := Measure.comap inc mQ
  obtain ⟨hDens,_,_,hDensity⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hGeom.metric.1 (S.metricData.surfaceMetrics s)
  obtain ⟨hAxisNull,_,_,⟨lo,hi,hLo,hLoTop,_,hLowerDensity,_⟩,_⟩ :=
    hDensity Gamma (fun h => by obtain ⟨k,hk,_⟩ := hFromDeck h; exact ⟨k,hk⟩)
      Wband hW hWcompact (fun h => (hMaps h).2)
  have hFlatLe : flat ≤ lo⁻¹ • μW := by
    intro B
    have hb := hLowerDensity B
    simp only [Measure.smul_apply,smul_eq_mul] at hb ⊢
    calc
      _ = lo⁻¹ * (lo * flat B) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hLo.ne' hLoTop,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (zero_le : (0 : ℝ≥0∞) ≤ lo⁻¹)
  have hFlatAC : flat ≪ μW := Measure.absolutelyContinuous_of_le_smul hFlatLe
  have hOffOpen : IsOpen off := original_off_axis_source_isOpen G ν Cb.chart
  have hIncEmbed : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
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
    hIncEmbed.comp (MeasurableEmbedding.subtype_coe hZR)
  let AX : Set V4 := {x | ASDGeometry.normalProjection x = 0}
  have hRange : ∀ᵐ x ∂flat, x ∈ range pos := by
    have hNoAxis : ∀ᵐ x ∂flat, x ∉ AX := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hAxisNull
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure V4)),hNoAxis] with x hx hnx
    have hxOff : x ∈ off :=
      (Set.ext_iff.mp (original_off_axis_source_eq ν Cb.chart) x).mpr
        ⟨hWsub hx,hnx⟩
    let z : off := ⟨x,hxOff⟩
    exact ⟨⟨z,(hEndCover z (subset_closure hx)).1⟩,rfl⟩
  have hPosMP : MeasurePreserving pos ζ μW :=
    measure_preserving_chart_inclusion volume pos hPosEmbed hW.measurableSet
      hDens.continuous.measurable.ennreal_ofReal hRange
  have hIncMP : MeasurePreserving inc mOff (mQ.restrict off) :=
    ⟨hIncEmbed.measurable,map_comap_subtype_coe hOffOpen.measurableSet mQ⟩
  have hIncFlat : Measure.QuasiMeasurePreserving inc mOff mQ :=
    hIncMP.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hIncWeighted : Measure.QuasiMeasurePreserving inc mOff μW :=
    hIncFlat.mono_right ((Measure.restrict_mono hQW le_rfl).absolutelyContinuous.trans hFlatAC)
  have hTransfer {rel : off → Prop} (h : ∀ᵐ z ∂ζ, rel z.val) : ∀ᵐ z ∂mOff, rel z := by
    have hV : ∀ᵐ x ∂μW, ∀ z : off, z.val = x → rel z := by
      rw [← hPosMP.map_eq]
      apply hPosEmbed.ae_map_iff.mpr
      filter_upwards [h] with z hz z' hz'
      exact (Subtype.ext hz' : z' = z.val).symm ▸ hz
    exact (hIncWeighted.ae hV).mono fun z hz => hz z rfl
  obtain ⟨hPhysicalMP,_⟩ :=
    OriginalASDEndColorsReadTheSameWeightedFullCoverFibers.the_same_actual_end_colors_pull_back_with_the_original_cover_density
      S hGeom s basePoint e (region e) (hOpen e) (fun q hq => (hRegion e q).mp hq)
  have hPhysicalQMP : Measure.QuasiMeasurePreserving p ζ (physVol e) :=
    (hPhysicalMP.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous).mono_right
      Measure.restrict_le_self.absolutelyContinuous
  let incRegion : region e → P := Subtype.val
  have hRegionMP : MeasurePreserving incRegion (physVol e) (μp.restrict (region e)) :=
    ⟨(MeasurableEmbedding.subtype_coe (hOpen e).measurableSet).measurable,
      map_comap_subtype_coe (hOpen e).measurableSet μp⟩
  have hPhysPull : Measure.QuasiMeasurePreserving (fun z : ZR => pc z.val) ζ μp :=
    (hRegionMP.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous).comp
      hPhysicalQMP
  have hFrameMatch (z : ZR) (a : Color) :
      Change z.val ((ColorFrame (p z)).symm a) = EndRead z a := by
    obtain ⟨time,htime,_,he⟩ := (hRegion e (pc z.val)).mp z.property
    have hSurj : Function.Surjective (read (ASDGeometry.endPoint G e time htime)) := by
      obtain ⟨K,hK⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value
        S.bundle e time htime
      intro x
      obtain ⟨b,hb⟩ := K.surjective (idColor.symm x)
      refine ⟨b,?_⟩
      change idColor (originalActualAdjointEndCoefficient S.bundle e _ b) = x
      rw [hK b,hb,idColor.apply_symm_apply]
    have hSurj' : Function.Surjective (read (pc z.val)) :=
      Eq.mp (congrArg (fun q : P => Function.Surjective (read q)) he) hSurj
    obtain ⟨v,hv⟩ := hSurj' a
    let T : Tensor := fun q => if h : pc z.val = q then
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
        (cast (congrArg adjFib h) v)
      else 0
    have hT : T (pc z.val) 0 = v := by simp [T]
    have hC : ColorFrame (p z) (zeroRead T (pc z.val)) = a := by
      have h := hFrame (p z) T
      change ColorFrame (p z) (zeroRead T (pc z.val)) = read (pc z.val) (T (pc z.val) 0) at h
      rw [hT] at h
      exact h.trans hv
    rw [(ColorFrame (p z)).symm_apply_eq.mpr hC.symm, hChange, hT, ← hv, hRead]
  run_tac liftM (recordBoundary "SAME_WEIGHTED_COORDINATE_AND_PHYSICAL_FIBER_READS")
  have hCutNorm : ∃ C : ℝ, ∀ y : M, ‖Cut y‖ ≤ C := by
    obtain ⟨C,hC⟩ := hCutCompact.exists_bound_of_continuousOn hCutCont.continuousOn
    refine ⟨max C 0,fun y => ?_⟩
    by_cases hy : y ∈ tsupport Cut
    · exact (hC y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
      exact le_max_right _ _
  have hRetOn (j : Fin 2) (f : L) :
      (fun q : P => (hRet j f).val.ofLp 0 q) =ᵐ[μp.restrict Phys]
        fun q => Cut q.val • Extend (Local j (T0 f)) q := by
    let fz := Extend (Local j (T0 f))
    let Physical : P → Z0 := fun q => Cut q.val • fz q
    obtain ⟨C,hC⟩ := hCutNorm
    have hScalarCont : Continuous (fun q : P => Cut q.val) := hCutCont.comp continuous_subtype_val
    have hMem : MemLp Physical 2 μp := (Lp.memLp fz).of_le_mul
      (hScalarCont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable fz))
      (Eventually.of_forall fun q => by
        change ‖Cut q.val • fz q‖ ≤ C * ‖fz q‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC q.val) (norm_nonneg _))
    apply (hReadIff (hRet j f) Physical hMem).mp
    have hPulled := hIncFlat.ae_eq_comp (hRestore j f)
    have hUread := (hInput j f).2.2.1
    have hExt := hPhysPull.ae_eq_comp (hExtend (Local j (T0 f)))
    have hEquality : ∀ᵐ z ∂ζ,
        χ z.val.val • (Input j f).1 z.val.val = Change z.val (Physical (pc z.val)) := by
      filter_upwards [hUread,hExt] with z hVal hAt
      change (Input j f).1 z.val.val = EndRead z (Local j (T0 f) (p z)) at hVal
      have hAt' : fz (pc z.val) = (ColorFrame (p z)).symm (Local j (T0 f) (p z)) := by
        simpa only [Function.comp_apply,dite_eq_left z.property] using hAt
      change χ z.val.val • (Input j f).1 z.val.val =
        Change z.val (Cut (Fcover z.val.val) • fz (pc z.val))
      rw [hVal,hCutValue _ z.val.property.1,hAt',map_smul,hFrameMatch]
    have hOffEquality : ∀ᵐ z : off ∂mOff,
        χ z.val • (Input j f).1 z.val = Change z (Physical (pc z)) :=
      hTransfer (rel := fun z => χ z.val • (Input j f).1 z.val = Change z (Physical (pc z)))
        hEquality
    filter_upwards [hPulled,hOffEquality] with z hz hw
    change (Read (hRet j f)).1 z.val =
      ContinuousMultilinearMap.uncurry0 ℝ V4 (χ z.val • (Input j f).1 z.val) at hz
    rw [hz,ContinuousMultilinearMap.uncurry0_apply]
    exact hw
  run_tac liftM (recordBoundary "SAME_B1327_PHYSICAL_CUTOFF_EQUALITY_ON_THE_SATURATED_SET")

  let embed : Core → Jet := ASDDomains.jetMap S.bundle J S.atlas g μp Aref Dref 0 2
  have hCoreZero (a : Core) : (fun p : P => (embed a).ofLp 0 p) =ᵐ[μp] zeroRead a.val.val := by
    let zz := CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) a.val.val 0
    have hm : MemLp zz 2 μp := a.val.property.2 (0 : Fin 3)
    have hm' : (fun p : P => (embed a).ofLp 0 p) =ᵐ[μp] zz := hm.coeFn_toLp
    apply hm'.trans
    apply Eventually.of_forall
    intro p
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p
        (CovariantSobolev.jetAt ad g Dref.val a.val.val 0 p
          (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p
        (a.val.val p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2
    rw [one_mul]
    apply congrArg (fun x : adjFib p =>
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p x i.2)
    change a.val.val p _ = a.val.val p _
    exact congrArg (a.val.val p) (Subsingleton.elim _ _)
  have hZeroOutside (j : Fin 2) (f : L) :
      ∀ᵐ p ∂μp, p ∉ Phys → (hRet j f).val.ofLp 0 p = 0 := by
    obtain ⟨core,hSupport,hLimit⟩ := hSupportCore j f
    let zeroSlot (a : Jet) : Lp Z0 2 μp := a.ofLp 0
    have hContinuous : Continuous zeroSlot :=
      PiLp.continuous_apply 2
        (fun i : Fin 3 => Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 0 i.val) 2 μp) 0
    obtain ⟨subseq,_,hAE⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((hContinuous.tendsto (hRet j f).val).comp hLimit)).exists_seq_tendsto_ae
    have hVanishing (n : ℕ) : ∀ᵐ p ∂μp, p ∉ Phys → zeroSlot (embed (core n)) p = 0 := by
      filter_upwards [hCoreZero (core n)] with p hp hOut
      change (embed (core n)).ofLp 0 p = 0
      rw [hp]
      apply PiLp.ext
      intro k
      change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p
        ((core n).val.val p (fun i => CovariantSobolev.metricFrame g p (k.1 i))) k.2 = 0
      rw [hSupport n p hOut,zero_apply,
        CovariantSobolev.metricFiberCoefficient_zero]
    filter_upwards [hAE,ae_all_iff.mpr hVanishing] with p hLim hV hOut
    have hEq : (fun n => zeroSlot (embed (core (subseq n))) p) = (fun _ => (0 : Z0)) :=
      funext fun n => hV (subseq n) hOut
    have hLim' : Tendsto (fun n => zeroSlot (embed (core (subseq n))) p) atTop
        (𝓝 (zeroSlot (hRet j f).val p)) := hLim
    rw [hEq] at hLim'
    apply PiLp.ext
    intro i
    have hProj : Continuous (fun z : Z0 => z.ofLp i) := PiLp.continuous_apply 2 _ i
    have hCoord := (hProj.tendsto (zeroSlot (hRet j f).val p)).comp hLim'
    exact tendsto_nhds_unique hCoord tendsto_const_nhds
  have hRetAll (j : Fin 2) (f : L) :
      (fun p : P => (hRet j f).val.ofLp 0 p) =ᵐ[μp]
        fun p => Cut p.val • Extend (Local j (T0 f)) p := by
    have hWithin : ∀ᵐ p : P ∂μp, p ∈ Phys →
        (hRet j f).val.ofLp 0 p = Cut p.val • Extend (Local j (T0 f)) p :=
      (ae_restrict_iff' hPhys.measurableSet).1 (hRetOn j f)
    filter_upwards [hWithin,hZeroOutside j f] with p hIn hOut
    by_cases hp : p ∈ Phys
    · exact hIn hp
    · have hCutZero : Cut p.val = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => hp (hCutSupp ht))
      rw [hOut hp,hCutZero,zero_smul]
  have hWideRead (j : Fin 2) (f : L) :
      (fun p : P => (hRet j f).val.ofLp 0 p) =ᵐ[μp.restrict {p : P | p.val ∈ Wide}]
        fun p => Extend (Local j (T0 f)) p := by
    have hWideOpen : IsOpen {p : P | p.val ∈ Wide} := hWide.preimage continuous_subtype_val
    have hWideMeas : MeasurableSet {p : P | p.val ∈ Wide} := hWideOpen.measurableSet
    filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le (hRetAll j f),
      ae_restrict_mem hWideMeas (μ := μp)] with p he hp
    rw [he,hCutOne p.val hp,one_smul]
  have hSlots := (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
    S hGeom 2 X hX).2
  have hJetOutside (j : Fin 2) (f : L) (k : Fin 3) :
      (fun p : P => (hRet j f).val.ofLp k p) =ᵐ[μp.restrict Physᶜ] fun _ => 0 :=
    (ae_restrict_iff' hPhys.measurableSet.compl).2
      (hSlots Phys hPhys (hRet j f) (hZeroOutside j f) k)
  run_tac liftM (recordBoundary "ALL_MEASURED_NATIVE_JETS_HAVE_THE_EXACT_CLOSED_SUPPORT")
  exact ⟨r,R₁,χ,η,hr,hrR,hQW,hQc,hχ,hη,hχOne,hχeta,hχQ,hηQ,hInvariant,hPhys,
    (fun p hp => (hImage p hp).1),hWide,hWideCenter,hWideIn,Cut,bump,Plate,Ksupp,
    hCutCont,hCutCompact,hCutSupp,hCutValue,hCutOne,hPlate,hPlateCenter,hPlateIn,hKcomp,hKWide,
    hBcont,hBcomp,hBbounds,hBone,hBSupp,hBsmooth,hBcharts,hRet,hSupportCore,hRetAll,hWideRead,hJetOutside⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_axis_end_patch_has_its_actual_native_h2_return_and_inner_partition_bump

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisPatchReturnsTheExactPhysicalEndValue
