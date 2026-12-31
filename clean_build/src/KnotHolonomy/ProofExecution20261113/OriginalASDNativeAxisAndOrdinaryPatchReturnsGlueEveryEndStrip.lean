import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisPatchReturnsTheExactPhysicalEndValue
import KnotHolonomy.ProofExecution20261113.OriginalASDFarAxisHasItsLiteralRationalCollarAndPositiveWeight
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteLocalReturnsGlueOnTheSameNativeCompactEndStrip
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSpectralColorAndNativeEntranceAreTheSameRead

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisAndOrdinaryPatchReturnsGlueEveryEndStrip

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1355:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_03ecfce99092_B1355_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem product_value_from_time_slices {A B : Type*}
    [MeasurableSpace B] [NormedAddCommGroup A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure B) [SFinite μ] (dt : Measure ℝ) [SFinite dt]
    (f g : Lp A 2 (μ.prod dt))
    (h : ∀ᵐ t ∂dt, ∀ᵐ y ∂μ, f (y,t) = g (y,t)) : f = g := by
  have hm : MeasurableSet {z : B × ℝ | f z = g z} :=
    (Lp.stronglyMeasurable f).measurableSet_eq_fun (Lp.stronglyMeasurable g)
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr h)

private theorem physical_cylinder_measure_preserving
    {A P : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure A) (μ : Measure P) (U : Set P) (hU : IsOpen U)
    (c : A ≃ₜ U) (h : Measure.map (fun a => (c a).val) m = μ.restrict U) :
    MeasurePreserving c m (Measure.comap (Subtype.val : U → P) μ) := by
  let i : U → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hc : Measurable c := c.continuous.measurable
  refine ⟨hc,hi.map_injective ?_⟩
  change Measure.map i (Measure.map c m) = Measure.map i (Measure.comap i μ)
  rw [Measure.map_map hi.measurable hc,map_comap_subtype_coe hU.measurableSet μ]
  exact h

private theorem measure_equiv_ae_values {A B Z : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    (c : A ≃ᵐ B) (hc : MeasurePreserving c μ ν) {f g : B → Z}
    (h : (fun a => f (c a)) =ᵐ[μ] fun a => g (c a)) : f =ᵐ[ν] g := by
  have hi := (MeasurePreserving.symm c hc).quasiMeasurePreserving.ae h
  filter_upwards [hi] with b hb
  change f (c (c.symm b)) = g (c (c.symm b)) at hb
  simpa only [MeasurableEquiv.apply_symm_apply] using hb


run_cmd recordBoundary "ORIGINAL_PRODUCT_READS_AND_CYLINDER_AE_HELPERS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_axis_patches_and_same_ordinary_returns_supply_the_actual_native_strips :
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
      ∀ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) →
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) →
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) →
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
                ∀ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) →
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) →
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) →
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
                   ∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
                     ASDReference.BoundaryNormalForm ν ell S.boundary →
                   ∀ (p₀ : UnitS3 × Completion.PositiveTime)
                     (hp₀ : endMap e p₀ ∉ Set.range (Completion.surfaceMap disk)), 1 < p₀.2.val →
                   ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                     let Lift := fun h : M → ℝ =>
                       ∀ s : Completion.Surface disk,
                         let Cb := S.atlas.charts s;
                         let U := ASDGeometry.uniformizingSource G ν Cb.chart;
                         let F := ASDGeometry.uniformizingMap G ν Cb.chart;
                         ContDiffOn ℝ ∞ (h ∘ F) U ∧
                         ∀ j : ℤ, Set.EqOn ((h ∘ F) ∘ ASDAdjoint.deckCoordinates ν j)
                           (h ∘ F) U;
                     let Patch := fun (x : M) =>
                       ∃ (Plate Wide Ksupp : Set M) (bump : M → ℝ)
                         (Return : Fin 2 → L →L[ℝ] X),
                         IsOpen Plate ∧ x ∈ Plate ∧ IsOpen Wide ∧
                         IsCompact Ksupp ∧ Ksupp ⊆ Wide ∧
                         Continuous bump ∧ (∀ q : M, bump q ∈ Icc (0 : ℝ) 1) ∧
                         (∀ q ∈ Plate, bump q = 1) ∧ tsupport bump ⊆ Ksupp ∧
                         ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => bump q.val) ∧ Lift bump ∧
                         ∀ (j : Fin 2) (f : L),
                           (fun q : P => (Return j f).val.ofLp 0 q) =ᵐ[
                             μp.restrict {q : P | q.val ∈ Wide}]
                             fun q => Extend (Local j (T0 f)) q;
                     (∀ q : region e, Patch q.val.val) →
                     let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
                     let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
                     let Am := fun m : ℕ => endMap e ''
                       {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ A m};
                     let Bm := fun m : ℕ => endMap e ''
                       {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ B m};
                     let σ := fun t : ℝ => Real.smoothTransition (8 * (t - 11 / 8)) *
                       Real.smoothTransition (8 * (25 / 8 - t));
                     let src := fun (m : ℕ) => {q : P | q ∈ region e ∧ readTime e q ∈ B m};
                     ∃ (β : ℕ → M → ℝ) (R : ℕ → Fin 2 → L →L[ℝ] X),
                       (∀ m, Continuous (β m) ∧ HasCompactSupport (β m) ∧
                         tsupport (β m) ⊆ Bm m ∧
                         (∀ x : M, β m x ∈ Icc (0 : ℝ) 1) ∧
                         (∀ x ∈ Am m, β m x = 1) ∧
                         (∀ z : UnitS3 × Completion.PositiveTime, β m (endMap e z) = σ (z.2.val - m)) ∧
                         ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => β m q.val)) ∧
                       (∀ (m : ℕ) (j : Fin 2) (f : L),
                         (fun q : P => (R m j f).val.ofLp 0 q) =ᵐ[μp]
                           fun q => (β m q.val)^2 • Extend (Local j (T0 f)) q) ∧
                       (∀ (m : ℕ) (j : Fin 2) (f : L),
                         (fun q : P => (R m j f).val.ofLp 0 q) =ᵐ[μp]
                           fun q => (σ (readTime e q - m))^2 • Extend (Local j (T0 f)) q) ∧
                       ∀ (m : ℕ) (j : Fin 2) (f : L) (k : Fin 3),
                         ∀ᵐ q : P ∂μp, q ∉ src m → (R m j f).val.ofLp k q = 0
:= by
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
    cyl hPoint hCylTime hVol
    e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L b freq C ι hι hFreq hRot hClosed hSym
    W includePair pairGraph hModes TB hTB hFinite F q τ ang δ
    T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
    Full Local hNorm hFull hLocal μp Z0 H0 EndColor Tensor zeroRead Jet Native
    ColorFrame Extend hFrame hExtend ell hOmega hNormal p₀ hp₀ hp₀Time X hX Lift Patch hOrdinary
    BandClosed Band Am Bm σ src
  have hνN : 0 < ν := by exact_mod_cast hν
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  letI : MeasurableSpace Color := borel Color
  letI : BorelSpace Color := ⟨rfl⟩
  obtain ⟨hqOmega,hqEll,_hWeight,hSmooth,hPositive,w,hw,hCollars⟩ :=
    OriginalASDFarAxisHasItsLiteralRationalCollarAndPositiveWeight.the_actual_far_axis_centers_supply_the_same_rational_collar_and_positive_weight
      S hGeom ell hνN hOmega hNormal hReg
  obtain ⟨S₀,ζ,_hS₀,_hRadius,hζ,hCollar,hAxisCenter⟩ := hCollars e
  obtain ⟨cylAxis,hPointAxis,_hTimeAxis,_hVolAxis,hAxis⟩ :=
    OriginalASDNativeAxisPatchReturnsTheExactPhysicalEndValue.the_same_original_axis_end_patch_has_its_actual_native_h2_return_and_inner_partition_bump
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  obtain ⟨FullAxis,LocalAxis,_hNormAxis,hFullAxis,hLocalAxis,_hGreenAxis,_hGreenLocal,hAxisReturns⟩ :=
    hAxis e hν z₀ b freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  run_tac liftM (recordBoundary "THE_ACTUAL_ORIGINAL_AXIS_RETURN_AND_COLLAR_HAVE_THE_FIXED_INPUTS")
  have hCylSame : cylAxis e = cyl e := by
    apply Homeomorph.ext
    intro z
    exact Subtype.ext (Subtype.ext ((hPointAxis e z).trans (hPoint e z).symm))
  have hFullSame (j : Fin 2) (f : L) : FullAxis j f = Full j f := by
    apply product_value_from_time_slices μ dt
    filter_upwards [hFullAxis f,hFull f] with t hg h
    fin_cases j
    · exact hg.1.symm.trans h.1
    · exact hg.2.symm.trans h.2
  have hPres : MeasurePreserving (cyl e).toMeasurableEquiv (cylVol e) (physVol e) :=
    physical_cylinder_measure_preserving (cylVol e) μp (region e) (hOpen e) (cyl e) (hVol e)
  have hLocalSame : LocalAxis = Local := by
    funext j
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    apply measure_equiv_ae_values (cyl e).toMeasurableEquiv hPres
    have hG : (fun z : Cyl e => LocalAxis j f (cylAxis e z)) =ᵐ[cylVol e]
        fun z => FullAxis j f (z.1,z.2.val) := hLocalAxis j f
    rw [hCylSame,hFullSame j f] at hG
    exact hG.trans (hLocal j f).symm
  run_tac liftM (recordBoundary "AXIS_PRODUCER_USES_THE_SAME_ACTUAL_CYLINDER_AND_BOTH_LOCAL_COLORS")
  let pt : P := ASDGeometry.endPoint G e p₀ hp₀
  let base : B := ASDGeometry.endBoundaryPoint G e p₀ hp₀
  have hAxisPatch (s : Completion.Surface disk) (p : UnitS3 × Completion.PositiveTime)
      (ht : 1 < p.2.val) (hp : endMap e p = Completion.surfaceMap disk s) :
      Patch (endMap e p) := by
    obtain ⟨_hCenterU,k₀,c,lo,hi,R,hpk,hArc,hlo,hloT,hThi,hR,hRin,hRS,hCenter⟩ :=
      hAxisCenter s p ht hp
    obtain ⟨δ₀,_hδ,_hCompact,_hU,_hAbove,_hEnd,_hDeck,hReturns⟩ :=
      hAxisReturns ColorFrame Extend hFrame hExtend hSmooth hPositive s pt
        p.2 lo hi hlo hloT hThi base c k₀ R S₀ hArc hR hRin hRS hCenter
        ell ((ell : ℚ) / (ν : ℚ)) hqEll ζ hζ hCollar
    obtain ⟨r,R₁,χ,η,hData⟩ :=
      hReturns (w s) (hw s).1 (hw s).2.1 (hw s).2.2.1 X hX
    let Cb := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν Cb.chart
    let Fc := ASDGeometry.uniformizingMap G ν Cb.chart
    let Wide := Fc '' (U ∩ interior {x : Model 4 | χ x = 1})
    rcases hData with
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hWide,_,_,hInner⟩
    obtain ⟨Cut,bump,Plate,Ksupp,_,_,_,_,_,hPlate,hPlatePoint,_,hK,hKW,
      hBump,_hBumpK,hRange,hOne,hSupp,hBS,hBL,Return,_hCore,_hRetFull,hRetWide,_hRetSupp⟩ := hInner
    have hOnPlate : endMap e p ∈ Plate := by
      have hAt : endMap e (Kb k₀,p.2) ∈ Plate :=
        Eq.mp (congrArg (fun x : M => x ∈ Plate) hCenter) hPlatePoint
      have hPair : (Kb k₀,p.2) = p := Prod.ext hpk.symm rfl
      exact (congrArg (endMap e) hPair) ▸ hAt
    refine ⟨Plate,Wide,Ksupp,bump,Return,hPlate,hOnPlate,hWide,hK,hKW,hBump,hRange,hOne,hSupp,
      hBS,hBL,?_⟩
    intro j f
    simpa only [hLocalSame] using hRetWide j f
  run_tac liftM (recordBoundary "ORIGINAL_AXIS_AND_ORDINARY_POINT_PATCH_RETURNS")

  obtain ⟨hBands,βAll,hβAll,hLiftAll⟩ :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  let β : ℕ → M → ℝ := fun m => βAll e m
  have hAboveOne {m : ℕ} {t : ℝ} (ht : t ∈ Band m) : 1 < t := by
    have hh : (5 / 4 : ℝ) + (m : ℝ) < t := ht.1
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hPatch (m : ℕ) (x : ↥(tsupport (β m))) : Patch x.val := by
    obtain ⟨p,hp,hEnd⟩ := (hβAll e m).2.2.1 x.property
    have ht : 1 < p.2.val := hAboveOne hp
    by_cases h : x.val ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,hs⟩ := h
      rw [← hEnd]
      exact hAxisPatch s p ht (hEnd.trans hs.symm)
    · have hOff : endMap e p ∉ Set.range (Completion.surfaceMap disk) :=
        Eq.mpr (congrArg (fun y : M => y ∉ Set.range (Completion.surfaceMap disk)) hEnd) h
      let q' : P := ASDGeometry.endPoint G e p hOff
      have hq' : q' ∈ region e := (hRegion e q').mpr ⟨p,hOff,ht,rfl⟩
      have he : q'.val = x.val := hEnd
      rw [← he]
      exact hOrdinary ⟨q',hq'⟩
  choose plate wider Ksupp bump Rloc hLoc using hPatch
  let Value (j : Fin 2) : L →L[ℝ] H0 :=
    Extend.toContinuousLinearMap.comp ((Local j).comp (T0.restrictScalars ℝ))
  have hGlue (m : ℕ) (j : Fin 2) :
      ∃ R : L →L[ℝ] X,
        (∀ f : L, (fun q : P => (R f).val.ofLp 0 q) =ᵐ[μp]
          fun q => (β m q.val)^2 • Extend (Local j (T0 f)) q) ∧
        ∀ f : L, ∀ k : Fin 3,
          (fun q : P => (R f).val.ofLp k q) =ᵐ[
            μp.restrict {q : P | q.val ∉ tsupport (β m)}] fun _ => 0 := by
    let I := ULift.{u} (↥(tsupport (β m)))
    let Pl (i : I) := plate m i.down
    let Wi (i : I) := wider m i.down
    let Ks (i : I) := Ksupp m i.down
    let Bump (i : I) := bump m i.down
    have hCover : tsupport (β m) ⊆ ⋃ i : I, Pl i :=
      fun x hx => mem_iUnion.mpr ⟨⟨⟨x,hx⟩⟩,(hLoc m ⟨x,hx⟩).2.1⟩
    have hSets (i : I) : IsOpen (Pl i) ∧ IsOpen (Wi i) ∧
        IsCompact (Ks i) ∧ Ks i ⊆ Wi i :=
      ⟨(hLoc m i.down).1,(hLoc m i.down).2.2.1,(hLoc m i.down).2.2.2.1,(hLoc m i.down).2.2.2.2.1⟩
    have hBump (i : I) : Continuous (Bump i) ∧
        (∀ x : M, Bump i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Pl i, Bump i x = 1) ∧ tsupport (Bump i) ⊆ Ks i ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => Bump i q.val) ∧ Lift (Bump i) := by
      rcases hLoc m i.down with ⟨_,_,_,_,_,hC,hR,hOne,hS,hSm,hLift,_⟩
      exact ⟨hC,hR,hOne,hS,hSm,hLift⟩
    have hRead (i : I) (f : L) :
        (fun q : P => (Rloc m i.down j f).val.ofLp 0 q) =ᵐ[
          μp.restrict {q : P | q.val ∈ Wi i}] fun q => Value j f q := by
      rcases hLoc m i.down with ⟨_,_,_,_,_,_,_,_,_,_,_,hRet⟩
      exact hRet j f
    obtain ⟨n,idx,ρ,R,hFinite,hρ,hSum,hZero,hSupp⟩ :=
      OriginalASDFiniteLocalReturnsGlueOnTheSameNativeCompactEndStrip.the_same_actual_compact_end_strip_has_one_native_h2_return_from_its_local_returns
        S hGeom hAdj hTan hνN (β m) (hβAll e m).1 (hβAll e m).2.1 (hβAll e m).2.2.2.1
        (hβAll e m).2.2.2.2.2.2 (fun s => hLiftAll s e m)
        I Pl Wi Ks Bump hSets hCover hBump
        X hX L (Value j) (fun i => Rloc m i.down j) hRead
    exact ⟨R,hZero,hSupp⟩
  choose R hR using hGlue
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_STRIP_HAS_BOTH_FINITE_NATIVE_RETURNS")
  have hProfile (m : ℕ) (q : P) (hq : q ∈ region e) :
      β m q.val = σ (readTime e q - m) := by
    obtain ⟨p,hp,ht,he⟩ := (hRegion e q).mp hq
    have hqVal : endMap e p = q.val := congrArg Subtype.val he
    have hqTime : readTime e q = p.2.val := he ▸ hTime e p hp ht
    rw [← hqVal,hqTime]
    exact (hβAll e m).2.2.2.2.2.1 p
  have hSupportIn (m : ℕ) (q : P) (hq : q.val ∈ tsupport (β m)) : q ∈ src m := by
    obtain ⟨p,hp,hqVal⟩ := (hβAll e m).2.2.1 hq
    have hOff : endMap e p ∉ Set.range (Completion.surfaceMap disk) :=
      Eq.mpr (congrArg (fun y : M => y ∉ Set.range (Completion.surfaceMap disk)) hqVal) q.property
    have ht : 1 < p.2.val := hAboveOne hp
    have he : ASDGeometry.endPoint G e p hOff = q := Subtype.ext hqVal
    have hqTime : readTime e q = p.2.val := he ▸ hTime e p hOff ht
    exact ⟨(hRegion e q).mpr ⟨p,hOff,ht,he⟩,hqTime.symm ▸ hp⟩
  refine ⟨β,R,fun m => hβAll e m,fun m j f => (hR m j).1 f,?_,?_⟩
  · intro m j f
    refine ((hR m j).1 f).trans ?_
    filter_upwards [hExtend (Local j (T0 f))] with q hq
    by_cases h : q ∈ region e
    · rw [hProfile m q h]
    · have hz : Extend (Local j (T0 f)) q = 0 := by
        simpa only [dite_eq_right h] using hq
      rw [hz,smul_zero,smul_zero]
  · intro m j f k
    have hOpenOutside : IsOpen {q : P | q.val ∉ tsupport (β m)} :=
      (isClosed_tsupport (β m)).isOpen_compl.preimage continuous_subtype_val
    have hOut := (ae_restrict_iff' (μ := μp) hOpenOutside.measurableSet).mp ((hR m j).2 f k)
    filter_upwards [hOut] with q hq hn
    exact hq (fun hs => hn (hSupportIn m q hs))

run_cmd recordBoundary "ACTUAL_AXIS_AND_ORDINARY_PATCHES_GLUE_THE_SAME_NATIVE_STRIPS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisAndOrdinaryPatchReturnsGlueEveryEndStrip
