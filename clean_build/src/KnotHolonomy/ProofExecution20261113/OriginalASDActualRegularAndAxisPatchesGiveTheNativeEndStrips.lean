import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisAndOrdinaryPatchReturnsGlueEveryEndStrip
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeRegularPatchReturnsTheExactPhysicalEndValue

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularAndAxisPatchesGiveTheNativeEndStrips

universe u



open KnotHolonomy.ProofExecution20261113

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"AGY51_BOUNDARY {stage}"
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

theorem the_actual_original_regular_and_axis_end_patches_supply_every_native_compact_strip_return :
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
    ColorFrame Extend hFrame hExtend ell hOmega hNormal p₀ hp₀ hp₀Time X hX
  have hνN : 0 < ν := by exact_mod_cast hν
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  letI : MeasurableSpace Color := borel Color
  letI : BorelSpace Color := ⟨rfl⟩
  obtain ⟨_, _, _, hSmooth, hPositive, _⟩ :=
    OriginalASDFarAxisHasItsLiteralRationalCollarAndPositiveWeight.the_actual_far_axis_centers_supply_the_same_rational_collar_and_positive_weight
      S hGeom ell hνN hOmega hNormal hReg
  obtain ⟨cylReg, hPointReg, _, _, hRegular⟩ :=
    OriginalASDNativeRegularPatchReturnsTheExactPhysicalEndValue.the_same_original_regular_end_patch_has_its_actual_native_h2_return_and_inner_partition_bump
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  obtain ⟨FullReg, LocalReg, _, hFullReg, hLocalReg, hRegularReturns⟩ :=
    hRegular e hν z₀ b freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  have hCylSame : cylReg e = cyl e := by
    apply Homeomorph.ext
    intro z
    exact Subtype.ext (Subtype.ext ((hPointReg e z).trans (hPoint e z).symm))
  have hFullSame (j : Fin 2) (f : L) : FullReg j f = Full j f := by
    apply product_value_from_time_slices μ dt
    filter_upwards [hFullReg f, hFull f] with t hRegTime hTime
    fin_cases j
    · exact hRegTime.1.symm.trans hTime.1
    · exact hRegTime.2.symm.trans hTime.2
  have hPres : MeasurePreserving (cyl e).toMeasurableEquiv (cylVol e) (physVol e) :=
    physical_cylinder_measure_preserving (cylVol e) μp (region e) (hOpen e) (cyl e) (hVol e)
  have hLocalSame : LocalReg = Local := by
    funext j
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    apply measure_equiv_ae_values (cyl e).toMeasurableEquiv hPres
    have hOnCyl : (fun z : Cyl e => LocalReg j f (cylReg e z)) =ᵐ[cylVol e]
        fun z => FullReg j f (z.1,z.2.val) := hLocalReg j f
    rw [hCylSame, hFullSame j f] at hOnCyl
    exact hOnCyl.trans (hLocal j f).symm
  run_tac liftM (recordBoundary "SAME_CYLINDER_AND_TWO_FOURIER_COLORS")
  refine
    OriginalASDNativeAxisAndOrdinaryPatchReturnsGlueEveryEndStrip.the_original_axis_patches_and_same_ordinary_returns_supply_the_actual_native_strips
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime cyl hPoint hCylTime hVol
      e hν z₀ b freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop Full Local hNorm hFull hLocal
      ColorFrame Extend hFrame hExtend ell hOmega hNormal p₀ hp₀ hp₀Time X hX ?_
  intro a
  obtain ⟨r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWide, _, _, hInner⟩ :=
    hRegularReturns ColorFrame Extend hFrame hExtend hSmooth hPositive a.val a.property X hX
  let Wide := ((Subtype.val : P → M) ∘ (extChartAt (𝓡 4) a.val).symm) ''
    Metric.ball (extChartAt (𝓡 4) a.val a.val) r
  obtain ⟨_, bump, Plate, Ksupp, _, _, _, _, _, hPlate, hPlateA, _, hK, hKW,
    hBump, _, hRange, hOne, hSupp, hSmoothBump, hLift, Return, _, hReturn, _⟩ := hInner
  refine ⟨Plate, Wide, Ksupp, bump, Return, hPlate, hPlateA, hWide, hK, hKW,
    hBump, hRange, hOne, hSupp, hSmoothBump, hLift, ?_⟩
  intro j f
  simpa only [hLocalSame] using hReturn j f

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularAndAxisPatchesGiveTheNativeEndStrips
