import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndInputHasItsActualNormalInverseAndEntrance
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedNativeEndStripsGiveTheirBoundedGlobalReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDExhaustedEndStripsGiveTheirExactGlobalCutoffGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput
import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndReturnSuppliesBothCompactParametrixDefects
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

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient Manifold Bundle KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndNormalInverseGivesTheTwoActualCompactSlots

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1345:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f17d83b02335_B1345_BOUNDARIES.log" .append fun out => do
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

set_option linter.style.haveILetI false in
theorem the_same_native_scalar_end_has_its_actual_cut_parametrix_and_two_compact_defects :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let Adj := ASDAdjoint.Fiber S.bundle;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
      (∀ e, Measurable (readTime e)) →
      let V := lp (fun _ : ℕ => ℂ) 2;
      let EndRf := fun e : Bool => Lp Color 2 (baseVol e);
      ∀ (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndRf e × EndRf e)),
        (∀ e v, readScalar e ((Complex.I : ℂ) • v) =
          WithLp.toLp 2 (-(readScalar e v).snd,(readScalar e v).fst)) →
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
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (ι : EndR →ₗᵢ[ℝ] EndH),
            let C := readScalar e;
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            T.adjoint = T →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            let squared := fun (x y : EndR) =>
              ∃ h : EndH, (ι x,h) ∈ T.graph ∧ (h,ι y) ∈ T.graph;
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                squared (C x).fst (C y).fst ∧ squared (C x).snd (C y).snd) →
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
                   let μp := S.measure;
                   let Cores := fun k => ASDDomains.OrbifoldCore S.bundle J S.atlas g μp Aref Dref 0 k;
                   let Native := fun k => ASDDomains.SobolevJetSet S.bundle J S.atlas g μp Aref Dref 0 k;
                   let Jet := fun k => ASDDomains.JetSpace μp 0 k;
                   let coreJet := fun k (v : Cores k) =>
                     ASDDomains.jetMap S.bundle J S.atlas g μp Aref Dref 0 k v;
                   let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                   let Z := CovariantSobolev.JetValue (n := 4)
                     (r := ASDDomains.coefficientDimension) 0 0;
                   let zeroRead := fun (v : Tensor) (q : P) =>
                     CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
                       ad g q ASDDomains.coefficientBasis (v q);
                   let H0 := Lp Z 2 μp;
                   let A0 := Lp Color 2 (physVol e);
                   ∀ (ColorFrame : ∀ q : region e, Z ≃ₗᵢ[ℝ] Color) (Extend : A0 →ₗᵢ[ℝ] H0),
                     (∀ (q : region e) (v : Tensor),
                       ColorFrame q (zeroRead v q.val) =
                         idColor (originalActualAdjointEndCoefficient S.bundle e q.val (v q.val 0))) →
                     (∀ u : A0, (fun q : P => Extend u q) =ᵐ[μp]
                       fun q => @dite Z (q ∈ region e) (Classical.propDecidable _)
                         (fun hq => (ColorFrame ⟨q,hq⟩).symm (u ⟨q,hq⟩)) (fun _ => 0)) →
                   ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
                     (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
                   ∀ (E0 : Y ≃ₗᵢ[ℝ] H0), (∀ y : Y, E0 y = y.val.ofLp 0) →
                   ∀ (N0 : X →L[ℝ] Y),
                     (∀ v : Cores 2, ∃ z : Cores 0,
                        z.val.val = (fun p => (φ p)⁻¹ • Δ (fun q => φ q • v.val.val q) p) ∧
                        ∀ x : X, x.val = coreJet 2 v → (N0 x).val = coreJet 0 z) →
                   ∀ (γ : ℝ), 0 < δ → δ < γ →
                     (∀ j : ℕ, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
                   ∀ (p₀ : UnitS3 × Completion.PositiveTime),
                       endMap e p₀ ∉ Set.range (Completion.surfaceMap disk) → 1 < p₀.2.val →
                   ∀ (endWeight : Bool → Completion.Ambient disk → ℝ),
                     let Cend := fun q : P => endWeight e q.val;
                     let χ := fun t : ℝ =>
                       Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
                     (∀ q : P, q ∈ region e → Cend q = χ (readTime e q)) →
                     (∀ q : P, q ∉ region e → Cend q = 0) →
                   ∀ (EndX : X →L[ℝ] X) (EndY : Y →L[ℝ] Y),
                     (∀ (a : Cores 2) (x : X), x.val = coreJet 2 a →
                       ∃ v : Cores 2, v.val.val = (fun q : P => (Cend q)^2 • a.val.val q) ∧
                         (EndX x).val = coreJet 2 v) →
                     (∀ (a : Cores 0) (y : Y), y.val = coreJet 0 a →
                       ∃ v : Cores 0, v.val.val = (fun q : P => (Cend q)^2 • a.val.val q) ∧
                         (EndY y).val = coreJet 0 v) →
                     letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
                     let σ := fun t : ℝ => Real.smoothTransition (8 * (t - 11 / 8)) *
                       Real.smoothTransition (8 * (25 / 8 - t));
                     let slab := fun m : ℕ => Set.Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
                     let src := fun m : ℕ => {q : P | q ∈ region e ∧ readTime e q ∈ slab m};
                   ∀ (Rloc : ℕ → Fin 2 → L →L[ℝ] X),
                     (∀ (m : ℕ) (j : Fin 2) (f : L),
                       (fun z : P => (Rloc m j f).val.ofLp 0 z) =ᵐ[μp]
                         fun z => (σ (readTime e z - m))^2 • Extend (Local j (T0 f)) z) →
                     (∀ (m : ℕ) (j : Fin 2) (f : L) (k : Fin 3),
                       ∀ᵐ z : P ∂μp, z ∉ src m → (Rloc m j f).val.ofLp k z = 0) →
                     let κ := normalShift δ e;
                     let Value := Extend.toContinuousLinearMap.comp (Local 0);
                     let Yval := E0.symm.toLinearIsometry.toContinuousLinearMap.comp Value;
                     ∃ (Ip TimeCut D1 D2 CutGraph : L →L[ℂ] L)
                        (Enter : H0 →L[ℝ] L) (EntranceGraph : X →L[ℝ] L)
                        (R : L →L[ℝ] X),
                       Ip.comp Bop = ContinuousLinearMap.id ℂ L ∧
                       Bop.comp Ip = ContinuousLinearMap.id ℂ L ∧
                       (∀ f : L, (fun t : ℝ => TimeCut f t) =ᵐ[dt] fun t => (χ t : ℂ) • f t) ∧
                       (∀ f : L, (fun t : ℝ => D1 f t) =ᵐ[dt]
                         fun t => ((deriv χ t : ℝ) : ℂ) • f t) ∧
                       (∀ f : L, (fun t : ℝ => D2 f t) =ᵐ[dt]
                         fun t => ((deriv (deriv χ) t : ℝ) : ℂ) • f t) ∧
                       (∀ h : H0, (fun q : P => Value (Enter h) q) =ᵐ[μp]
                         (region e).indicator (fun q => h q)) ∧
                       (∀ x : X, TimeCut (T0 (EntranceGraph x)) = TimeCut (Enter (x.val.ofLp 0))) ∧
                       (∀ x : X, TimeCut (Bop (EntranceGraph x)) = TimeCut (Enter (E0 (N0 x)))) ∧
                       (∀ f : L, (fun q : P => (R f).val.ofLp 0 q) =ᵐ[μp]
                         fun q => Cend q • Value (T0 f) q) ∧
                       (∀ f : L, E0 (N0 (R f)) = Value (Bop (CutGraph f))) ∧
                       let Kcut := (2 : ℂ) • D1.comp Tt + (D2 + ((2 * κ : ℝ) : ℂ) • D1).comp T0;
                       let JY := Enter.comp E0.toLinearIsometry.toContinuousLinearMap;
                       T0.comp CutGraph = TimeCut.comp T0 ∧
                       Bop.comp CutGraph = TimeCut.comp Bop - Kcut ∧
                       IsCompactOperator (D1.comp Tt) ∧ IsCompactOperator (D1.comp T0) ∧
                       IsCompactOperator (D2.comp T0) ∧
                       ∃ (Bend : Y →L[ℝ] X) (DX : X →L[ℝ] X) (DY : Y →L[ℝ] Y),
                         Bend = R.comp (((Ip.comp TimeCut).restrictScalars ℝ).comp JY) ∧
                         DX = -(R.comp (((Ip.comp Kcut).restrictScalars ℝ).comp EntranceGraph)) ∧
                         DY = Yval.comp (((Kcut.comp (Ip.comp TimeCut)).restrictScalars ℝ).comp JY) ∧
                         EndX - Bend.comp N0 = DX ∧ EndY - N0.comp Bend = DY ∧
                         IsCompactOperator DX ∧ IsCompactOperator DY := by
  classical
  intro K disk ν omega S G P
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
    Adj ad Tan AdjMap TanMap hAdj hTan hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime
    physVol hTimeMeas V EndRf readScalar hI cyl hPoint hClock hVol
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T dt L
  intro b freq ι C hι hFreq hSelf hClosed hSym W includePair pairGraph hModes
    squared TB hReduction hTB hFinite F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  intro Full Local hNorm hFull hLocal μp Cores Native Jet coreJet Tensor Z zeroRead H0 A0
    ColorFrame Extend hFrame hExtend X Y hX hY E0 hE0 N0 hN0 γ hδ hγ hGap p₀ hp₀ ht₀
    endWeight Cend χ hEndIn hEndOut EndX EndY hEndX hEndY
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  intro σ slab src Rloc hRloc hRlocSupp κ Value Yval
  obtain ⟨ReadColor,Into,ZeroExt,Enter,_hRead,_hInto,hZero,hEnter,hValue,
      Ip,_Im,TimeCut,EntranceGraph,_ReadTime,hIpL,hIpR,_hImL,_hImR,_hAdjoint,
      hTimeCut,hTimeValue,_hEntranceU,_hEntranceLoad,hEntranceX,hEntranceY⟩ :=
    OriginalASDSameNativeEndInputHasItsActualNormalInverseAndEntrance.the_actual_native_end_inputs_supply_the_same_buffered_graph_with_the_weighted_inverse
      S hAdj hTan hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime hTimeMeas
      readScalar hI cyl hPoint hClock hVol e hν z₀ b freq ι hι hFreq hSelf hClosed hSym
      hModes TB hReduction hTB hFinite T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
      Full Local hNorm hFull hLocal ColorFrame Extend hFrame hExtend X Y hX hY E0 hE0 N0 hN0
      γ hδ hγ hGap p₀.2 ht₀
  run_tac liftM (recordBoundary "SAME_ACTUAL_NORMAL_INVERSE_AND_NATIVE_ENTRANCE")
  obtain ⟨_Cenergy,_hEnergy,M0,M1,M2,Gstrip,hM0,hM1,hM2,hGstrip,hStripOps,
    _hStripSupport,_hStripEnergy,_hStripSum,Rall,_hRbound,_hRsum,_hRCoeSum,hRlow⟩ :=
    OriginalASDTranslatedNativeEndStripsGiveTheirBoundedGlobalReturn.the_original_native_end_returns_glue_with_the_same_translated_strip_energy
      S hGeom (fun e => e = false) hWeight region readTime hOpen hRegion hTime hTimeMeas
      cyl hPoint hClock hVol e p₀ hp₀ X hX ColorFrame Extend hFrame hExtend
      V b freq TB hTB hFreq hFinite T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
      C Full Local hFull hLocal Rloc hRloc hRlocSupp
  obtain ⟨C0,C1,C2,Gcut,hC0,hC1,hC2,_hGcutDef,_hGcutLimit,hCutOps,hCutSupp,hCutCompact⟩ :=
    OriginalASDExhaustedEndStripsGiveTheirExactGlobalCutoffGraph.the_same_normal_end_strips_sum_to_their_actual_sine_cutoff_and_compact_commutators
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
      M0 M1 M2 Gstrip hM0 hM1 hM2 hGstrip hStripOps
  let CutGraph : L →L[ℂ] L := Gcut 0
  let D1 : L →L[ℂ] L := C1 0
  let D2 : L →L[ℂ] L := C2 0
  let R : L →L[ℝ] X := Rall 0 0
  let Kcut := (2 : ℂ) • D1.comp Tt + (D2 + ((2 * κ : ℝ) : ℂ) • D1).comp T0
  let rv := fun t : ℝ => χ t ^ (1 : ℕ)
  have hrv : rv = χ := funext fun t => pow_one (χ t)
  have hC0Eq : C0 0 = TimeCut := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have hh : (fun t : ℝ => C0 0 f t) =ᵐ[dt] fun t => (rv t : ℂ) • f t := hC0 0 f
    rw [hrv] at hh
    exact hh.trans (hTimeCut f).symm
  have hD1 (f : L) : (fun t : ℝ => D1 f t) =ᵐ[dt] fun t => ((deriv χ t : ℝ) : ℂ) • f t := by
    have hh : (fun t : ℝ => D1 f t) =ᵐ[dt] fun t => ((deriv rv t : ℝ) : ℂ) • f t := hC1 0 f
    rwa [hrv] at hh
  have hD2 (f : L) : (fun t : ℝ => D2 f t) =ᵐ[dt]
      fun t => ((deriv (deriv χ) t : ℝ) : ℂ) • f t := by
    have hh : (fun t : ℝ => D2 f t) =ᵐ[dt]
        fun t => ((deriv (deriv rv) t : ℝ) : ℂ) • f t := hC2 0 f
    rwa [hrv] at hh
  have hCutT0 : T0.comp CutGraph = TimeCut.comp T0 := by
    have hh : T0.comp CutGraph = (C0 0).comp T0 := (hCutOps 0).1
    rwa [hC0Eq] at hh
  have hCutB : Bop.comp CutGraph = TimeCut.comp Bop - Kcut := by
    have hh : Bop.comp CutGraph = (C0 0).comp Bop - (2 : ℂ) • D1.comp Tt -
        (D2 + ((2 * κ : ℝ) : ℂ) • D1).comp T0 := (hCutOps 0).2.2.2.2.1
    rw [hC0Eq,sub_sub] at hh
    exact hh
  obtain ⟨hCompT,hComp0,hComp20⟩ := hCutCompact 0
  run_tac liftM (recordBoundary "SAME_STRIPS_AND_SINE_CUTOFF_FORM_THE_COMPACT_COMMUTATOR")
  have hPhysicalMul (f : L) :
      (fun p : P => χ (readTime e p) • Value f p) =ᵐ[μp]
        fun p => Cend p • Value f p := by
    filter_upwards [hExtend (Local 0 f)] with p hp
    by_cases hpr : p ∈ region e
    · rw [hEndIn p hpr]
    · have hv : Value f p = 0 := by
        change Extend (Local 0 f) p = 0
        change Extend (Local 0 f) p = (if hp : p ∈ region e then
          (ColorFrame ⟨p,hp⟩).symm (Local 0 f ⟨p,hp⟩) else 0) at hp
        simpa only [dite_eq_right hpr] using hp
      rw [hv,smul_zero,smul_zero]
  have hEndCut (f : L) :
      (fun p : P => Value (TimeCut f) p) =ᵐ[μp] fun p => Cend p • Value f p :=
    (hTimeValue f).trans (hPhysicalMul f)
  have hRRead (f : L) : (fun p : P => (R f).val.ofLp 0 p) =ᵐ[μp]
      fun p => Cend p • Value (T0 f) p := by
    have hh : (fun p : P => (R f).val.ofLp 0 p) =ᵐ[μp]
        fun p => rv (readTime e p) • Value (T0 f) p := hRlow 0 0 f
    rw [hrv] at hh
    exact hh.trans (hPhysicalMul (T0 f))
  obtain ⟨cylG,hPointG,_hTimeG,_hVolG,hGreen⟩ :=
    OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput.the_same_far_physical_native_return_has_the_literal_normal_graph_load
      S hAdj hTan hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime
  obtain ⟨FullG,LocalG,_hNormG,hFullG,hLocalG,hReadGreen⟩ :=
    hGreen e hν z₀ b freq C ι hι hFreq (hI e) hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  have hCylSame : cylG e = cyl e := by
    apply Homeomorph.ext
    intro z
    exact Subtype.ext (Subtype.ext ((hPointG e z).trans (hPoint e z).symm))
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  have hFullSame (j : Fin 2) (f : L) : FullG j f = Full j f := by
    apply product_value_from_time_slices μ dt
    filter_upwards [hFullG f,hFull f] with t hg h
    fin_cases j
    · exact hg.1.symm.trans h.1
    · exact hg.2.symm.trans h.2
  have hPres : MeasurePreserving (cyl e).toMeasurableEquiv (cylVol e) (physVol e) :=
    physical_cylinder_measure_preserving (cylVol e) μp (region e) (hOpen e) (cyl e) (hVol e)
  have hLocalSame : LocalG = Local := by
    funext j
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    apply measure_equiv_ae_values (cyl e).toMeasurableEquiv hPres
    have hG : (fun z : Cyl e => LocalG j f (cylG e z)) =ᵐ[cylVol e]
        fun z => FullG j f (z.1,z.2.val) := hLocalG j f
    rw [hCylSame,hFullSame j f] at hG
    exact hG.trans (hLocal j f).symm
  have hExactGreen :=
    (hReadGreen ColorFrame Extend hFrame hExtend X Y hX hY E0 hE0 N0 hN0).2.2.2
  rw [hLocalSame] at hExactGreen
  have hRLoad (f : L) : E0 (N0 (R f)) = Value (Bop (CutGraph f)) := by
    have ht : T0 (CutGraph f) = TimeCut (T0 f) := DFunLike.congr_fun hCutT0 f
    have hzero : (fun p : P => (R f).val.ofLp 0 p) =ᵐ[μp]
        fun p => Extend (Local 0 (T0 (CutGraph f))) p := by
      rw [ht]
      exact (hRRead f).trans (hEndCut (T0 f)).symm
    have hSupp : ∀ᵐ t : ℝ ∂dt, t < 2 → T0 (CutGraph f) t = 0 ∧ Bop (CutGraph f) t = 0 :=
      (hCutSupp 0 f).mono fun _ ht hlt => ⟨(ht hlt).2.1,(ht hlt).2.2.1⟩
    have he := hExactGreen (CutGraph f) 0 (R f) hSupp hzero
    exact (congrArg E0 he).trans (E0.apply_symm_apply _)
  run_tac liftM (recordBoundary "SAME_FUBINI_AND_PHYSICAL_CYLINDER_IDENTIFY_THE_LITERAL_NATIVE_LOAD")
  let realMap (D : L →L[ℂ] L) : L →L[ℝ] L := D.restrictScalars ℝ
  let Kr := (2 : ℝ) • (realMap D1).comp (realMap Tt) +
    (realMap D2 + (2 * κ) • realMap D1).comp (realMap T0)
  have hKvalue (f : L) : Kcut f = Kr f := by
    change (2 : ℂ) • D1 (Tt f) + (D2 (T0 f) + ((2 * κ : ℝ) : ℂ) • D1 (T0 f)) =
      (2 : ℝ) • D1 (Tt f) + (D2 (T0 f) + (2 * κ : ℝ) • D1 (T0 f))
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast
    rfl
  have hIpLr : (realMap Ip).comp (realMap Bop) = ContinuousLinearMap.id ℝ L :=
    ContinuousLinearMap.ext fun f => DFunLike.congr_fun hIpL f
  have hIpRr : (realMap Bop).comp (realMap Ip) = ContinuousLinearMap.id ℝ L :=
    ContinuousLinearMap.ext fun f => DFunLike.congr_fun hIpR f
  have hCutT0r : (realMap T0).comp (realMap CutGraph) = (realMap TimeCut).comp (realMap T0) :=
    ContinuousLinearMap.ext fun f => DFunLike.congr_fun hCutT0 f
  have hCutBr : (realMap Bop).comp (realMap CutGraph) = (realMap TimeCut).comp (realMap Bop) - Kr := by
    apply ContinuousLinearMap.ext
    intro f
    change Bop (CutGraph f) = TimeCut (Bop f) - Kr f
    rw [← hKvalue]
    exact DFunLike.congr_fun hCutB f
  let JY := Enter.comp E0.toLinearIsometry.toContinuousLinearMap
  obtain ⟨Bend,DX,DY,hBend,hDX,hDY,hEndXD,hEndYD,hDXcomp,hDYcomp⟩ :=
    OriginalASDSameNativeEndReturnSuppliesBothCompactParametrixDefects.the_same_end_inverse_with_its_native_square_has_the_exact_two_compact_defects
      S hGeom (fun e => e = false) hWeight hAdj hTan X Y hX hY N0 hN0
      e (region e) (readTime e) endWeight (hOpen e) (hRegion e) hEndIn hEndOut
      V ReadColor Extend Local Into ZeroExt Enter hEnter E0 hE0
      (realMap T0) (realMap Tt) (realMap Bop) (realMap Ip) (realMap CutGraph)
      (realMap TimeCut) (realMap D1) (realMap D2) κ
      hTimeCut hD1 hD2 hIpLr hIpRr hCutT0r hCutBr hCompT hComp0 hComp20 hEndCut hValue
      R EntranceGraph hRRead hRLoad hEntranceX hEntranceY EndX EndY hEndX hEndY
  refine ⟨Ip,TimeCut,D1,D2,CutGraph,Enter,EntranceGraph,R,hIpL,hIpR,hTimeCut,hD1,hD2,
    hValue,hEntranceX,hEntranceY,hRRead,hRLoad,hCutT0,hCutB,hCompT,hComp0,hComp20,
    Bend,DX,DY,?_,?_,?_,hEndXD,hEndYD,hDXcomp,hDYcomp⟩
  · exact hBend
  · rw [hDX]
    apply ContinuousLinearMap.ext
    intro x
    change -(R (Ip (Kr (EntranceGraph x)))) = -(R (Ip (Kcut (EntranceGraph x))))
    rw [hKvalue]
  · rw [hDY]
    apply ContinuousLinearMap.ext
    intro y
    change Yval (Kr (Ip (TimeCut (JY y)))) = Yval (Kcut (Ip (TimeCut (JY y))))
    rw [hKvalue]

run_cmd recordBoundary "ACTUAL_CUT_PARAMETRIX_AND_BOTH_COMPACT_NATIVE_DEFECTS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndNormalInverseGivesTheTwoActualCompactSlots
