import KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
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

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient Manifold Bundle KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1339:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0efd4367ca60_B1339_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

elab "actualGreen1339% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "actualCore1339%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDRegularLocalFunctionRestoresItsActualCompactCores"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "weighted_jets_zero_on_open")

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

private theorem measurePreserving_physical_cylinder
    {A P : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure A) (μ : Measure P) (U : Set P) (hU : IsOpen U)
    (c : A ≃ₜ U) (h : Measure.map (fun a => (c a).val) m = μ.restrict U) :
    MeasurePreserving c m (Measure.comap (Subtype.val : U → P) μ) := by
  let i : U → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hc : Measurable c := c.continuous.measurable
  refine ⟨hc, hi.map_injective ?_⟩
  change Measure.map i (Measure.map c m) = Measure.map i (Measure.comap i μ)
  rw [Measure.map_map hi.measurable hc, map_comap_subtype_coe hU.measurableSet μ]
  exact h

private theorem integral_physical_frame
    {P Z A : Type*} [MeasurableSpace P] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure P) (U : Set P) (hU : MeasurableSet U)
    (F : ∀ q : U, Z ≃ₗᵢ[ℝ] A) (u : U → A) (z v : P → Z)
    (hz : ∀ᵐ q : U ∂(Measure.comap (Subtype.val : U → P) μ),
      z q.val = (F q).symm (u q)) :
    (∫ p, inner ℝ (z p) (v p) ∂(μ.restrict U)) =
      ∫ q : U, inner ℝ (u q) (F q (v q.val)) ∂(Measure.comap (Subtype.val : U → P) μ) := by
  let i : U → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hU
  rw [← map_comap_subtype_coe hU μ, hi.integral_map]
  apply integral_congr_ae
  filter_upwards [hz] with q hq
  change inner ℝ (z q.val) (v q.val) = _
  rw [hq]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    ((F q).inner_map_map ((F q).symm (u q)) (v q.val)).symm

private theorem compact_times {P : Type*} [TopologicalSpace P] {U K : Set P}
    (hK : IsCompact K) (hKU : K ⊆ U) (t : U → ℝ) (ht : Continuous t)
    (hpos : ∀ q, 1 < t q) :
    ∃ a b : ℝ, 1 < a ∧ a ≤ b ∧ ∀ q : U, q.val ∈ K → t q ∈ Icc a b := by
  let i : U → P := Subtype.val
  have hpre : IsCompact (i ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by
      intro q hq
      exact ⟨⟨q,hKU hq⟩,rfl⟩)
  let s := t '' (i ⁻¹' K)
  have hs : IsCompact s := hpre.image ht
  by_cases hne : s.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hs.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨b,hb,hmax⟩ := hs.exists_isMaxOn hne continuous_id.continuousOn
    have ha' : 1 < a := by
      obtain ⟨q,_,rfl⟩ := ha
      exact hpos q
    refine ⟨a,b,ha',hmax ha,?_⟩
    intro q hq
    exact ⟨hmin (show t q ∈ s from ⟨q,hq,rfl⟩),
      hmax (show t q ∈ s from ⟨q,hq,rfl⟩)⟩
  · refine ⟨2,2,by norm_num,le_rfl,?_⟩
    intro q hq
    exact (hne ⟨t q,q,hq,rfl⟩).elim

private theorem prod_ae_zero_before
    {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure B) [SigmaFinite μ]
    (m : Measure ℝ) [SigmaFinite m] (v : Lp F 2 (μ.prod m))
    (h : ∀ᵐ t ∂m, ∀ᵐ y ∂μ, t < 2 → v (y,t) = 0) :
    ∀ᵐ z ∂(μ.prod m), z.2 < 2 → v z = 0 := by
  have hMeas : MeasurableSet {z : B × ℝ | z.2 < 2 → v z = 0} := by
    have hlt : MeasurableSet {z : B × ℝ | z.2 < 2} := measurableSet_lt measurable_snd measurable_const
    have heq : MeasurableSet {z : B × ℝ | v z = 0} :=
      (Lp.stronglyMeasurable v).measurableSet_eq_fun stronglyMeasurable_zero
    convert hlt.compl.union heq using 1
    ext z
    exact imp_iff_not_or
  exact (Measure.ae_prod_iff_ae_ae hMeas).mpr ((Measure.ae_ae_comm hMeas).mpr h)

run_cmd recordBoundary "PHYSICAL_FRAME_INTEGRAL_AND_PRODUCT_SUPPORT_HELPERS"

set_option linter.style.haveILetI false in
theorem the_same_far_physical_native_return_has_the_literal_normal_graph_load :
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
                   let Far := {q : P | q.val ∈ actualFarAmbient disk e 2};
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
                   (∀ (U : Set P) (v : Tensor), IsOpen U → CovariantSobolev.SmoothTensor ad v →
                     (∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0) →
                     ∃ a : Cores 2, a.val.val = v) ∧
                   IsClosed Far ∧ Far ⊆ region e ∧
                   ∀ (f : L) (j : Fin 2) (x : X),
                     (∀ᵐ t : ℝ ∂dt, t < 2 → T0 f t = 0 ∧ Bop f t = 0) →
                     ((fun q : P => x.val.ofLp 0 q) =ᵐ[μp]
                       fun q => Extend (Local j (T0 f)) q) →
                     N0 x = E0.symm (Extend (Local j (Bop f))) := by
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
    Adj ad Tan AdjMap TanMap hAdj hTan hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hCyl,hReadTime,hMeasure,hPhysical⟩ :=
    OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity.the_same_original_physical_end_obeys_its_exact_weighted_spectral_green_identity
      S hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hCyl,hReadTime,hMeasure,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hSpec⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full,Local,hNorm,hFull,hLocal,?_⟩
  run_tac liftM (recordBoundary "SAME_SPECTRAL_COLORS_AND_ACTUAL_CYLINDER")
  intro μp Cores Native Jet coreJet Tensor Z zeroRead H0 A0 Far
    ColorFrame Extend hFrame hExtend X Y hX hY E0 hE0 N0 hN0
  let Eb := S.bundle
  let b := ASDDomains.coefficientBasis
  letI : IsLocallyFiniteMeasure μp :=
    (actualGreen1339% "actual_metric_volume_locally_finite") g μp hGeom.volume
  have makeCore (U : Set P) (v : Tensor) (_hU : IsOpen U)
      (hSmooth : CovariantSobolev.SmoothTensor ad v)
      (hKc : ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0) :
      ∃ a : Cores 2, a.val.val = v := by
    obtain ⟨Kc,hKc,_,hvZero⟩ := hKc
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor Eb S.atlas 0 v := by
      let Kamb : Set (Completion.Ambient disk) := Subtype.val '' Kc
      have hKamb : IsCompact Kamb := hKc.image continuous_subtype_val
      have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ Kamb := by
        intro x hx hx'
        obtain ⟨q,_,rfl⟩ := hx'
        exact q.property hx
      intro s
      let C := S.atlas.charts s
      let cover := ASDGeometry.uniformizingMap G ν C.chart
      let Uc := ASDGeometry.uniformizingSource G ν C.chart
      let F := originalActualOffAxisCoverTensor Eb J C 0 v
      have hUc : IsOpen Uc := ASDGeometry.uniformizingSource_isOpen G ν C.chart
      have hCover : ContinuousOn cover Uc :=
        C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
          (fun _ hz => hz)
      have hReadF := original_actual_off_axis_cover_tensor_full_value Eb J C 0 v
      have hOff := original_actual_off_axis_cover_tensor_is_smooth Eb J (Nat.ne_of_gt C.positive_order) C 0 v hSmooth
      refine original_smooth_native_tensor_lift_is_orbifold Eb C 0 v F ?_ hReadF
      intro z hz
      by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
      · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
          by_contra h
          exact ho ⟨hz,h⟩
        have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ Kamb :=
          (hCover.continuousAt (hUc.mem_nhds hz)).tendsto.eventually
            (hKamb.isClosed.isOpen_compl.mem_nhds (hAxis _ hzAxis))
        have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
          filter_upwards [hlocal] with y hy
          by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
          · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y,hyOff⟩
            let q := ASDAdjoint.coverPoint ν C.chart y'
            have hq : q ∉ Kc := fun h => hy ⟨q,h,rfl⟩
            apply ContinuousMultilinearMap.ext
            intro args
            calc
              F y args = C.fiberIsometry y' (v q (fun i => ASDAdjoint.coverTangent ν C.chart y' (args i))) :=
                hReadF y' args
              _ = (0 : OriginalCoverTensorSpace 0) args := by rw [hvZero q hq]; simp
          · change originalActualOffAxisCoverTensor Eb J C 0 v y = 0
            simp [originalActualOffAxisCoverTensor,hyOff]
        exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt
    let readJet (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => (1 : ℝ)) v j
    have hMeas := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 v hSmooth (fun _ => 1) measurable_const
    have hJ (j : ℕ) : MemLp (readJet j) 2 μp := by
      let Zj := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
      letI : MeasurableSpace Zj := borel Zj
      letI : BorelSpace Zj := ⟨rfl⟩
      have hm : Measurable (readJet j) := hMeas j
      refine (actualGreen1339% "memLp_of_compact_norm") hm.aestronglyMeasurable ?_ hKc ?_
      · apply continuous_iff_continuousAt.mpr
        intro a
        let ca := extChartAt (𝓡 4) a
        let D := AdjointTensorChartReadout.chartDomain Eb J a
        let Uc := ca.source ∩ ca ⁻¹' D
        have hUc : Uc = ca.source ∩ (trivializationAt ad Adj a).baseSet :=
          AdjointTensorPhysicalChartGreen.chart_domain_preimage Eb J a
        have hUOpen : IsOpen Uc := by
          rw [hUc]
          exact (isOpen_extChartAt_source (I := 𝓡 4) a).inter (trivializationAt ad Adj a).open_baseSet
        have haU : a ∈ Uc := by
          rw [hUc]
          exact ⟨mem_extChartAt_source a,mem_baseSet_trivializationAt ad Adj a⟩
        let bF := stdOrthonormalBasis ℝ ad
        let vj := AdjointHigherCovariantJets.smoothJetTensor Eb J g Aref Dref v hSmooth j
        let fr := AdjointTensorChartReadout.localReadout Eb J g a bF vj
        have hvj := AdjointHigherCovariantJets.smoothJetTensor_smooth Eb J g Aref Dref v hSmooth j
        have hC : ContinuousOn (fun p => ‖fr (ca p)‖) Uc :=
          (AdjointTensorChartReadout.localReadout_smooth Eb J g a bF vj hvj).continuousOn.norm.comp
            ((continuousOn_extChartAt (I := 𝓡 4) a).mono inter_subset_left) (fun _ hp => hp.2)
        apply (hC.continuousAt (hUOpen.mem_nhds haU)).congr_of_eventuallyEq
        filter_upwards [hUOpen.mem_nhds haU] with p hp
        have hN := AdjointTensorChartReadout.localReadout_norm_oldCFC Eb J g a bF b vj (ca p) hp.2
        have he := (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val b
          (fun _ => 1) v j p (vj p)
          (AdjointHigherCovariantJets.smoothJetTensor_full_value Eb J g Aref Dref v hSmooth j p).symm)
        change readJet j p = _ at he
        simp only [one_smul] at he
        rw [he]
        have hinv : (extChartAt (𝓡 4) a).symm (ca p) = p := ca.left_inv hp.1
        rw [hinv] at hN
        exact hN.symm
      · intro p hp
        exact (actualCore1339%) g Dref.val b v hKc.isClosed.isOpen_compl hvZero j p hp
    exact ⟨⟨⟨v,hSmooth,fun j => hJ j.val⟩,hOrb⟩,rfl⟩
  run_tac liftM (recordBoundary "ALL_ORIGINAL_COMPACT_SMOOTH_TESTS_HAVE_NATIVE_ORDER_TWO_CORES")
  have hFarCl : IsClosed Far :=
    (actualFarAmbient_isClosed disk e 2 (by norm_num)).preimage continuous_subtype_val
  have hFarSub : Far ⊆ region e := by
    intro p hp
    obtain ⟨z,hz,hzp⟩ := (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) p.val).mp hp
    have hoff : endMap e z ∉ range (Completion.surfaceMap disk) := by
      change endMap e z = p.val at hzp
      rw [hzp]
      exact p.property
    exact (hRegion e p).mpr ⟨z,hoff,by linarith,Subtype.ext hzp⟩
  have hFarCyl (p : Cyl e) (hp : 2 ≤ p.2.val) : (cyl e p).val ∈ Far :=
    (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) _).mpr
      ⟨(p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩), hp, (hCyl e p).symm⟩
  refine ⟨makeCore,hFarCl,hFarSub,?_⟩
  intro f j x hSmall hx
  let adjTest (v : Tensor) (p : P) := φ p • Δ (fun q => (φ q)⁻¹ • v q) p
  let Test (U : Set P) (v : Tensor) :=
    CovariantSobolev.SmoothTensor ad v ∧
      ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0
  obtain ⟨hNativeGreen,hUnique⟩ :=
    OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests.the_actual_completed_scalar_operator_agrees_with_its_physical_weak_form_on_each_open_set
      S hGeom (fun e => e = false) hWeight hAdj hTan X Y hX hY N0 hN0
  let y : Y := E0.symm (Extend (Local j (Bop f)))
  have hy : y.val.ofLp 0 = Extend (Local j (Bop f)) := by
    rw [← hE0 y]
    exact E0.apply_symm_apply _
  have hc : MeasurePreserving (cyl e).toMeasurableEquiv (cylVol e) (physVol e) :=
    measurePreserving_physical_cylinder (cylVol e) μp (region e) (hOpen e) (cyl e) (hMeasure e)
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = dt.restrict timeSet :=
    map_comap_subtype_coe measurableSet_Ioi dt
  letI : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  let emb (p : Cyl e) : B × ℝ := (p.1,p.2.val)
  have hEmb : MeasurePreserving emb (cylVol e) ((μ.prod dt).restrict (univ ×ˢ timeSet)) := by
    refine ⟨measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd),?_⟩
    change Measure.map (Prod.map id (Subtype.val : Time → ℝ)) ((baseVol e).prod timeVol) =
      ((baseVol e).prod dt).restrict (univ ×ˢ timeSet)
    rw [← Measure.map_prod_map (baseVol e) timeVol measurable_id measurable_subtype_coe,
      Measure.map_id, hTimeMap, ← Measure.prod_restrict, Measure.restrict_univ]
  have hRegExtend (w : L) :
      ∀ᵐ q : region e ∂(physVol e), Extend (Local j w) q.val =
        (ColorFrame q).symm (Local j w q) := by
    have he := (ae_restrict_iff_subtype (hOpen e).measurableSet).mp
      (ae_mono Measure.restrict_le_self (hExtend (Local j w)))
    filter_upwards [he] with q hq
    simpa only [dite_eq_left q.property] using hq
  have hFarExtend (w : L) (hw : ∀ᵐ t ∂dt, t < 2 → w t = 0) :
      ∀ᵐ p ∂μp, p ∉ Far → Extend (Local j w) p = 0 := by
    have hSlices : ∀ᵐ t ∂dt, ∀ᵐ z ∂μ, t < 2 → Full j w (z,t) = 0 := by
      filter_upwards [hFull w,hw] with t ht htw
      fin_cases j
      · filter_upwards [ht.1,Lp.coeFn_zero (E := Color) (p := 2) (μ := μ)] with z hz hzero hlt
        have he := htw hlt
        have hcomponent : (C (w t)).fst = 0 := by
          rw [he,map_zero]
          rfl
        exact hz.symm.trans ((congrArg (fun u : EndR => u z) hcomponent).trans hzero)
      · filter_upwards [ht.2,Lp.coeFn_zero (E := Color) (p := 2) (μ := μ)] with z hz hzero hlt
        have he := htw hlt
        have hcomponent : (C (w t)).snd = 0 := by
          rw [he,map_zero]
          rfl
        exact hz.symm.trans ((congrArg (fun u : EndR => u z) hcomponent).trans hzero)
    have hProd := prod_ae_zero_before μ dt (Full j w) hSlices
    have hOnCyl := hEmb.quasiMeasurePreserving.ae (ae_mono Measure.restrict_le_self hProd)
    have hZeroCyl : ∀ᵐ p : Cyl e ∂(cylVol e), (cyl e p).val ∉ Far → Local j w (cyl e p) = 0 := by
      filter_upwards [hOnCyl,hLocal j w] with p hp hread hfar
      exact hread.trans (hp (lt_of_not_ge (fun h => hfar (hFarCyl p h))))
    have hInv := (MeasurePreserving.symm (cyl e).toMeasurableEquiv hc).quasiMeasurePreserving.ae hZeroCyl
    have hZeroRegion : ∀ᵐ p : region e ∂(physVol e), p.val ∉ Far → Local j w p = 0 := by
      filter_upwards [hInv] with p hp
      simpa only [Homeomorph.toMeasurableEquiv_symm_coe,Homeomorph.apply_symm_apply] using hp
    have hInnerReg : ∀ᵐ p : region e ∂(physVol e), p.val ∉ Far → Extend (Local j w) p.val = 0 := by
      filter_upwards [hZeroRegion,hRegExtend w] with p hz he hp
      rw [he,hz hp,map_zero]
    have hr' : ∀ᵐ p ∂(μp.restrict (region e)), p ∉ Far → Extend (Local j w) p = 0 :=
      (ae_restrict_iff_subtype (hOpen e).measurableSet).mpr hInnerReg
    have hr := (ae_restrict_iff' (hOpen e).measurableSet).mp hr'
    filter_upwards [hr,hExtend (Local j w)] with p hp he hpf
    by_cases hpr : p ∈ region e
    · exact hp hpr hpf
    · change Extend (Local j w) p =
        (if hp : p ∈ region e then (ColorFrame ⟨p,hp⟩).symm (Local j w ⟨p,hp⟩) else 0) at he
      simpa only [dite_eq_right hpr] using he
  have hxFar := hFarExtend (T0 f) (hSmall.mono fun _ hp ht => (hp ht).1)
  have hyFar := hFarExtend (Bop f) (hSmall.mono fun _ hp ht => (hp ht).2)
  run_tac liftM (recordBoundary "LITERAL_INPUT_AND_LOAD_VANISH_OFF_THE_ACTUAL_FAR_END")
  have hZeroTest : Test ∅ 0 :=
    ⟨CovariantSobolev.SmoothTensor_zero ad 0,∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩
  have hAdjZero : adjTest 0 = 0 := by
    obtain ⟨Kc,_,hsub,hzero⟩ := (hNativeGreen ∅ isOpen_empty 0 hZeroTest).2.2.1.2
    funext p
    exact hzero p (fun hp => hsub hp)
  obtain ⟨sZero,hsZero⟩ := makeCore ∅ 0 isOpen_empty hZeroTest.1 hZeroTest.2
  have hTimeOn : Continuous (fun p : region e => readTime e p.val) := by
    have hEq : (fun p : region e => readTime e p.val) =
        fun p => ((cyl e).symm p).2.val := by
      funext p
      simpa only [Homeomorph.apply_symm_apply] using hReadTime e ((cyl e).symm p)
    rw [hEq]
    exact continuous_subtype_val.comp (continuous_snd.comp (cyl e).symm.continuous)
  have hTimePos (p : region e) : 1 < readTime e p.val := by
    have hp := hReadTime e ((cyl e).symm p)
    rw [(cyl e).apply_symm_apply p] at hp
    rw [hp]
    exact ((cyl e).symm p).2.property
  have hRegional (v : Tensor) (hv : Test (region e) v) :
      (∫ p, inner ℝ (y.val.ofLp 0 p) (zeroRead v p) ∂(μp.restrict (region e))) =
        ∫ p, inner ℝ (x.val.ofLp 0 p) (zeroRead (adjTest v) p) ∂(μp.restrict (region e)) := by
    obtain ⟨Kc,hKc,hsub,hvzero⟩ := hv.2
    obtain ⟨s,hs⟩ := makeCore (region e) v (hOpen e) hv.1 ⟨Kc,hKc,hsub,hvzero⟩
    obtain ⟨a,b,ha,hab,hBand⟩ := compact_times hKc hsub _ hTimeOn hTimePos
    have hOut (p : region e) (hp : readTime e p.val ∉ Icc a b) : s.val.val p.val 0 = 0 := by
      rw [hs,hvzero p.val (fun h => hp (hBand p h))]
      rfl
    have hZero (p : region e) : sZero.val.val p.val 0 = 0 := by rw [hsZero]; rfl
    have hXRead : ∀ᵐ p : region e ∂(physVol e), x.val.ofLp 0 p.val =
        (ColorFrame p).symm (Local j (T0 f) p) := by
      have hSub : ∀ᵐ p : region e ∂(physVol e), x.val.ofLp 0 p.val =
          Extend (Local j (T0 f)) p.val :=
        (ae_restrict_iff_subtype (hOpen e).measurableSet).mp
          (ae_mono Measure.restrict_le_self hx)
      filter_upwards [hSub,hRegExtend (T0 f)] with p hp he
      exact hp.trans he
    have hYRead : ∀ᵐ p : region e ∂(physVol e), y.val.ofLp 0 p.val =
        (ColorFrame p).symm (Local j (Bop f) p) := by
      rw [hy]
      exact hRegExtend (Bop f)
    rw [integral_physical_frame μp (region e) (hOpen e).measurableSet ColorFrame
      (Local j (Bop f)) (y.val.ofLp 0) (zeroRead v) hYRead,
      integral_physical_frame μp (region e) (hOpen e).measurableSet ColorFrame
      (Local j (T0 f)) (x.val.ofLp 0) (zeroRead (adjTest v)) hXRead]
    let readColor (v : Tensor) (p : region e) : Color :=
      idColor (originalActualAdjointEndCoefficient Eb e p.val (v p.val 0))
    have hRead (v : Tensor) (p : region e) : readColor v p = ColorFrame p (zeroRead v p.val) :=
      (hFrame p v).symm
    have hReadZero (p : region e) : ColorFrame p (zeroRead (0 : Tensor) p.val) = 0 := by
      change ColorFrame p ((CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad g p.val ASDDomains.coefficientBasis) 0) = _
      rw [map_zero,map_zero]
    have hReal (w₀ w₁ z₀ z₁ : Color) :
        (paired w₀ w₁ z₀ z₁).re = inner ℝ w₀ z₀ + inner ℝ w₁ z₁ := by
      dsimp only [paired]
      simp [Complex.mul_re]
    fin_cases j
    · obtain ⟨hl,hr,he⟩ := (hSpec a b ha hab s sZero (fun p hp => ⟨hOut p hp,hZero p⟩)).2.2.2.2 f
      refine real_integral_of_complex (physVol e) _ _ _ _ hl hr ?_ ?_ he
      · intro p
        change (paired (Local 0 (Bop f) p) (Local 1 (Bop f) p)
          (readColor s.val.val p) (readColor sZero.val.val p)).re = _
        simp only [hReal,hs,hsZero,hRead,hReadZero,inner_zero_right,add_zero] <;> rfl
      · intro p
        change (paired (Local 0 (T0 f) p) (Local 1 (T0 f) p)
          (readColor (adjTest s.val.val) p) (readColor (adjTest sZero.val.val) p)).re = _
        simp only [hReal,hs,hsZero,hAdjZero,hRead,hReadZero,inner_zero_right,add_zero] <;> rfl
    · obtain ⟨hl,hr,he⟩ := (hSpec a b ha hab sZero s (fun p hp => ⟨hZero p,hOut p hp⟩)).2.2.2.2 f
      refine real_integral_of_complex (physVol e) _ _ _ _ hl hr ?_ ?_ he
      · intro p
        change (paired (Local 0 (Bop f) p) (Local 1 (Bop f) p)
          (readColor sZero.val.val p) (readColor s.val.val p)).re = _
        simp only [hReal,hs,hsZero,hRead,hReadZero,inner_zero_right,zero_add] <;> rfl
      · intro p
        change (paired (Local 0 (T0 f) p) (Local 1 (T0 f) p)
          (readColor (adjTest sZero.val.val) p) (readColor (adjTest s.val.val) p)).re = _
        simp only [hReal,hs,hsZero,hAdjZero,hRead,hReadZero,inner_zero_right,zero_add] <;> rfl
  run_tac liftM (recordBoundary "EXACT_ORIGINAL_REGIONAL_REAL_GREEN_FROM_TWO_SPECTRAL_COLORS")
  have hRegionEq := hUnique (region e) (hOpen e) x y hRegional
  have hComplementEq := hUnique Farᶜ hFarCl.isOpen_compl x y (by
    intro v hv
    have hzY : ∀ᵐ p ∂(μp.restrict Farᶜ), y.val.ofLp 0 p = 0 := by
      apply (ae_restrict_iff' hFarCl.isOpen_compl.measurableSet).mpr
      rw [hy]
      exact hyFar
    have hzX : ∀ᵐ p ∂(μp.restrict Farᶜ), x.val.ofLp 0 p = 0 := by
      apply (ae_restrict_iff' hFarCl.isOpen_compl.measurableSet).mpr
      filter_upwards [hx,hxFar] with p hp hz hpf
      exact hp.trans (hz hpf)
    calc
      _ = ∫ _ : P, (0 : ℝ) ∂(μp.restrict Farᶜ) := integral_congr_ae (by
        filter_upwards [hzY] with p hp
        rw [hp,inner_zero_left])
      _ = _ := integral_congr_ae (by
        filter_upwards [hzX] with p hp
        rw [hp,inner_zero_left]))
  apply E0.injective
  rw [hE0 (N0 x),hE0 y]
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' (hOpen e).measurableSet).mp hRegionEq,
    (ae_restrict_iff' hFarCl.isOpen_compl.measurableSet).mp hComplementEq] with p hp hc
  by_cases hpf : p ∈ Far
  · exact hp (hFarSub hpf)
  · exact hc hpf

run_cmd recordBoundary "SAME_NATIVE_CLOSED_OUTPUT_ON_THE_FULL_PHYSICAL_DOMAIN"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput
