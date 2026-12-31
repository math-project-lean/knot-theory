import KnotHolonomy.ProofExecution20261113.OriginalASDActualExteriorEndGreenAndFirstJetsEnterTheirOrdinaryChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet
import KnotHolonomy.ProofExecution20261113.OriginalASDExactFlatGreenInputsGiveOneBoundedLocalJetMap
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeRegularPatchReturnsTheExactPhysicalEndValue

universe u


open KnotHolonomy.ProofExecution20261113

set_option linter.style.haveILetI false

private def recordBoundary (stage : String) : IO Unit :=
  IO.println s!"AGY49_BOUNDARY {stage}"

run_cmd recordBoundary "IMPORTS"

private theorem boundedIsometricRead
    {A X V F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} (B : A →L[ℝ] Lp V 2 μ) (H : X → V ≃ₗᵢ[ℝ] F)
    (h : ∀ a, ∃ v : Lp F 2 μ, (fun x => v x) =ᵐ[μ] fun x => H x (B a x)) :
    ∃ R : A →L[ℝ] Lp F 2 μ, ∀ a, (fun x => R a x) =ᵐ[μ] fun x => H x (B a x) := by
  classical
  choose R hR using h
  let Rl : A →ₗ[ℝ] Lp F 2 μ :=
    { toFun := R
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [hR (a + b), hR a, hR b, Lp.coeFn_add (R a) (R b),
          Lp.coeFn_add (B a) (B b)] with x hab ha hb hsum hB
        change R (a + b) x = (R a + R b) x
        change (B a + B b) x = B a x + B b x at hB
        change (R a + R b) x = R a x + R b x at hsum
        rw [hab, map_add B, hB, map_add, hsum, ha, hb]
      map_smul' := by
        intro k a
        apply Lp.ext
        filter_upwards [hR (k • a), hR a, Lp.coeFn_smul k (R a), Lp.coeFn_smul k (B a)]
          with x hka ha hsmul hB
        change R (k • a) x = (k • R a) x
        change (k • B a) x = k • B a x at hB
        change (k • R a) x = k • R a x at hsmul
        rw [hka, map_smul B, hB, map_smul, hsmul, ha] }
  have hNorm (a : A) : ‖Rl a‖ ≤ ‖B‖ * ‖a‖ := by
    have hEq : eLpNorm (fun x => R a x) 2 μ = eLpNorm (fun x => B a x) 2 μ :=
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (R a)) (Lp.aestronglyMeasurable (B a))
        ((hR a).mono fun x hx => by
          change R a x = H x (B a x) at hx
          rw [hx]
          exact (H x).norm_map _)
    change ‖R a‖ ≤ ‖B‖ * ‖a‖
    rw [Lp.norm_def, hEq, ← Lp.norm_def]
    exact B.le_opNorm a
  exact ⟨Rl.mkContinuous ‖B‖ hNorm, hR⟩

private abbrev E4 := Model 4

private theorem compactSmoothProduct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} (hW : IsOpen W) {v : E4 → F}
    (hv : ContDiff ℝ ∞ v) (hvK : HasCompactSupport v) (hvW : tsupport v ⊆ W)
    {A : E4 → F →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A W) :
    ContDiff ℝ ∞ (fun x => A x (v x)) ∧ HasCompactSupport (fun x => A x (v x)) := by
  have hSub : tsupport (fun x => A x (v x)) ⊆ tsupport v :=
    closure_mono (fun x hx hz => hx (by change A x (v x) = 0; rw [hz, map_zero]))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hvK.of_isClosed_subset (isClosed_tsupport _) hSub⟩
  intro x
  by_cases hx : x ∈ W
  · exact ((hA.clm_apply hv.contDiffOn) x hx).contDiffAt (hW.mem_nhds hx)
  · have he : (fun y => A y (v y)) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun h => hx (hvW h))]
        with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem closedChartPullback
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (Q : Set E4), IsCompact Q → Q ⊆ (extChartAt (𝓡 4) a).target →
      ∀ {p : P → Prop}, (∀ᵐ q ∂(S.measure : Measure P), p q) →
        ∀ᵐ z ∂(volume : Measure E4).restrict Q, p ((extChartAt (𝓡 4) a).symm z) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro a Q hQ hQt
  let c := extChartAt (𝓡 4) a
  let m := (volume : Measure E4).restrict Q
  let μ := (S.measure : Measure P)
  let Phys := c.source ∩ c ⁻¹' Q
  let dens := m.withDensity (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G S.metricData.metric a z))
  obtain ⟨hPhys, hMap, lo, _, hlo, _, _, hLo, hHi, _⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt
  have hChart : AEMeasurable c (μ.restrict Phys) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hHaar : AEMeasurable c.symm m :=
    aemeasurable_restrict_of_measurable_subtype hQ.measurableSet
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt).domRestrict.measurable
  have hBack : AEMeasurable c.symm dens :=
    hHaar.mono_ac (Measure.absolutelyContinuous_of_le_smul hHi)
  have hInverse : Measure.map c.symm dens = μ.restrict Phys := calc
    _ = Measure.map c.symm (Measure.map c (μ.restrict Phys)) := congrArg (Measure.map c.symm) hMap.symm
    _ = Measure.map (c.symm ∘ c) (μ.restrict Phys) :=
      (show AEMeasurable c.symm (Measure.map c (μ.restrict Phys)) from
        hMap.symm ▸ hBack).map_map_of_aemeasurable hChart
    _ = μ.restrict Phys :=
      (Measure.map_congr (ae_restrict_of_forall_mem hPhys.measurableSet
        (fun q hq => c.left_inv hq.1))).trans Measure.map_id
  have hlo0 : ENNReal.ofReal lo ≠ 0 := (ENNReal.ofReal_pos.mpr hlo).ne'
  have hReverse : m ≤ (ENNReal.ofReal lo)⁻¹ • dens := calc
    _ = (ENNReal.ofReal lo)⁻¹ • (ENNReal.ofReal lo • m) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hlo0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := smul_le_smul_left _ hLo
  intro p hp
  have hr := hp.filter_mono (ae_mono (Measure.restrict_le_self (s := Phys) (μ := μ)))
  exact (ae_of_ae_map hBack (hInverse.symm ▸ hr)).filter_mono
    (Measure.absolutelyContinuous_of_le_smul hReverse).ae_le

run_cmd recordBoundary "BOUNDED_CHART_TRANSPORT"

theorem the_same_original_regular_end_patch_has_its_actual_native_h2_return_and_inner_partition_bump :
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
                   let μp := (S.measure : Measure P);
                   let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
                   let H0 := Lp Z0 2 μp;
                   let EndColor := Lp Color 2 (physVol e);
                   let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                   let zeroRead := fun (a : Tensor) (q : P) =>
                     CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 0)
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
                   ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ p : P, 0 < φ p) →
                   ∀ a : P, a ∈ region e →
                     let Eu := Model 4;
                     let C0 := extChartAt (𝓡 4) a;
                     let x₀ := C0 a;
                     let U := AdjointTensorChartReadout.chartDomain S.bundle J a;
                     let toAmbient := (Subtype.val : P → M) ∘ C0.symm;
                     ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                       ∃ (r R : ℝ) (χ η : Eu → ℝ),
                         let Q := Metric.closedBall x₀ R;
                         let Phys := C0.source ∩ C0 ⁻¹' Q;
                         let Wide := toAmbient '' Metric.ball x₀ r;
                         0 < r ∧ r < R ∧ IsCompact Q ∧ Q ⊆ U ∧
                         ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
                         (∀ x ∈ Metric.ball x₀ r, χ x = 1) ∧
                         tsupport χ ⊆ interior {x : Eu | η x = 1} ∧
                         tsupport χ ⊆ interior Q ∧ tsupport η ⊆ interior Q ∧
                         IsClosed Phys ∧ Phys ⊆ region e ∧
                         IsOpen Wide ∧ a.val ∈ Wide ∧ Wide ⊆ toAmbient '' Q ∧
                         ∃ (Cut bump : M → ℝ) (Plate Ksupp : Set M),
                           Continuous Cut ∧ HasCompactSupport Cut ∧ tsupport Cut ⊆ toAmbient '' Q ∧
                           (∀ p : P, p ∈ C0.source → Cut p.val = χ (C0 p)) ∧
                           (∀ p ∈ Wide, Cut p = 1) ∧
                           IsOpen Plate ∧ a.val ∈ Plate ∧ Plate ⊆ Ksupp ∧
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
                               (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[μp]
                                 fun p => Cut p.val • Extend (Local j (T0 f)) p) ∧
                             (∀ (j : Fin 2) (f : L),
                               (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[
                                 μp.restrict {p : P | p.val ∈ Wide}]
                                 fun p => Extend (Local j (T0 f)) p) ∧
                             ∀ (j : Fin 2) (f : L) (k : Fin 3),
                               (fun p : P => (Return j f).val.ofLp k p) =ᵐ[μp.restrict Physᶜ]
                                 fun _ => 0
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ
    ad0 adjFib tanFib AdjMap TanMap hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl, hPoint, hTimeRead, hMeasure, hEnd⟩ :=
    OriginalASDActualExteriorEndGreenAndFirstJetsEnterTheirOrdinaryChart.the_actual_exterior_normal_value_and_load_supply_the_same_native_regular_green_inputs
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl, hPoint, hTimeRead, hMeasure, ?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    b freq C ι hι hFreq hRot hClosed hSym Wpair includePair pairGraph hModes TB hTB hFinite
    F qfreq τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full, Local, hNorm, hFull, hLocal, hGreen⟩ :=
    hEnd e hν z₀ b freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full, Local, hNorm, hFull, hLocal, ?_⟩
  let read := fun (q : P) (x : ASDAdjoint.Fiber S.bundle q) =>
    (idColor (originalActualAdjointEndCoefficient S.bundle e q x) : Color)
  intro μp Z0 H0 EndColor Tensor zeroRead Jet Native ColorFrame Extend hColor hExtend
    hφSmooth hφPos a ha Eu C0 x₀ U toAmbient X hX
  let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0
  let W0 := EuclideanSpace ℝ I0
  let gram := fun x : Eu => (CovariantSobolev.chartMetric g a x : Matrix (Fin 4) (Fin 4) ℝ)
  let mi := fun A : Matrix (Fin 4) (Fin 4) ℝ => @Inv.inv _ Matrix.inv A
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let D := fun (i : Fin 4) (w : Eu → W0) x => fderiv ℝ w x (dir i)
  obtain ⟨W, hW, hxW, hKW, hKU, hKend, lo, hi, hlo, hhi, hTimeW,
    lower, zero, Change, hGram, hGramPos, hLower, hZero, hChange, hOperator, hInputs⟩ :=
    hGreen hφSmooth hφPos a ha
  let mW := (volume : Measure Eu).restrict W
  let LW := Lp W0 2 mW
  let Test := fun (v : Eu → W0) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W
  let Qflat := fun (v : Eu → W0) (x : Eu) =>
    -(∑ j : Fin 4, ∑ i : Fin 4, D j (D i (fun y => mi (gram y) i j • v y)) x) -
      (∑ i : Fin 4, D i (fun y => (lower i y).adjoint (v y)) x) + (zero x).adjoint (v x)
  let get := fun (j : Fin 2) (s : L) (x : Eu) =>
    @dite W0 (C0.symm x ∈ region e) (Classical.propDecidable _)
      (fun h => Change x (Local j s ⟨C0.symm x,h⟩)) (fun _ => 0)
  have hWU : W ⊆ U := subset_closure.trans hKU
  have hUt : U ⊆ C0.target := fun _ hx => hx.1
  have hWK : W ⊆ closure W := subset_closure
  have hpEnd (x : Eu) (hx : x ∈ W) : C0.symm x ∈ region e := hKend x (hWK hx)
  obtain ⟨ZeroChange, hZeroChange, hCompleted⟩ :=
    OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet.the_same_regular_h2_read_identifies_the_exact_completed_physical_zero_jet
      S hGeom a (closure W) hKW (hKU)
  have hFrameFor (x : Eu) (hx : x ∈ W) (ZChange : Z0 ≃ₗᵢ[ℝ] W0)
      (hZ : ∀ v : Tensor, ZChange (zeroRead v (C0.symm x)) =
        AdjointTensorChartReadout.localReadout S.bundle J (p := 0) g a
          (stdOrthonormalBasis ℝ ad0) v x) (c : Color) :
      ZChange ((ColorFrame ⟨C0.symm x, hpEnd x hx⟩).symm c) = Change x c := by
    let p := C0.symm x
    obtain ⟨z, hz, _, hq⟩ := (hRegion e p).mp (hpEnd x hx)
    have hSurj : Surjective (read p) := by
      have h := original_actual_adjoint_end_coefficient_is_same_unitary_value S.bundle e z hz
      rw [hq] at h
      obtain ⟨I, hI⟩ := h
      intro c'
      obtain ⟨y, hy⟩ := idColor.surjective c'
      obtain ⟨v, hv⟩ := I.surjective y
      refine ⟨v, ?_⟩
      change idColor (originalActualAdjointEndCoefficient S.bundle e p v) = c'
      rw [hI, hv, hy]
    obtain ⟨v, hv⟩ := hSurj c
    let tensor : Tensor := Function.update (fun _ => 0) p (ContinuousMultilinearMap.constOfIsEmpty ℝ _ v)
    have hTensor : tensor p 0 = v := by simp [tensor]
    have hLeft := hColor ⟨p, hpEnd x hx⟩ tensor
    change ColorFrame ⟨p, hpEnd x hx⟩ (zeroRead tensor p) = read p (tensor p 0) at hLeft
    rw [hTensor, hv] at hLeft
    have hRight := hChange x hx tensor
    change Change x (read p (tensor p 0)) = _ at hRight
    rw [hTensor, hv] at hRight
    have hInv : (ColorFrame ⟨p, hpEnd x hx⟩).symm c = zeroRead tensor p := by
      rw [← hLeft, LinearIsometryEquiv.symm_apply_apply]
    rw [hInv]
    exact (hZ tensor).trans hRight.symm
  have hFrame (x : Eu) (hx : x ∈ W) (c : Color) :
      ZeroChange x ((ColorFrame ⟨C0.symm x, hpEnd x hx⟩).symm c) = Change x c :=
    hFrameFor x hx (ZeroChange x) (fun v => hZeroChange x v (hWU hx)) c
  obtain ⟨_, _, _, _, _, _, _, _, _, hChartL2⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a (closure W) hKW (hKU.trans hUt)
  obtain ⟨_, _, _, _, ReadK, _, hReadK, _⟩ := hChartL2 I0
  let Restrict : Lp W0 2 ((volume : Measure Eu).restrict (closure W)) →L[ℝ] LW :=
    Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono_set (volume : Measure Eu) hWK)
  have hRestrict (f : Lp W0 2 ((volume : Measure Eu).restrict (closure W))) :
      (fun x => Restrict f x) =ᵐ[mW] fun x => f x :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono_set (volume : Measure Eu) hWK) f
  have hPhysical (s : EndColor) :
      ∀ᵐ x ∂mW, ∀ hx : C0.symm x ∈ region e,
        Extend s (C0.symm x) = (ColorFrame ⟨C0.symm x,hx⟩).symm (s ⟨C0.symm x,hx⟩) := by
    have h := closedChartPullback S hGeom a (closure W) hKW (hKU.trans hUt) (hExtend s)
    filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono_set (volume : Measure Eu) hWK))]
      with x hx hxe
    exact hx.trans (dite_eq_left hxe)
  have hBuild (j : Fin 2) (Op : L →L[ℂ] L)
      (hex : ∀ f, ∃ v : LW, (fun x => v x) =ᵐ[mW] get j (Op f)) :
      ∃ R : L →L[ℝ] LW, ∀ f, (fun x => R f x) =ᵐ[mW] get j (Op f) := by
    let EndValue : L →L[ℝ] EndColor := (Local j).comp (Op.restrictScalars ℝ)
    let Base : L →L[ℝ] LW := Restrict.comp (ReadK.comp (Extend.toContinuousLinearMap.comp EndValue))
    have hb (f : L) : (fun x => Base f x) =ᵐ[mW] fun x => Extend (Local j (Op f)) (C0.symm x) :=
      (hRestrict (ReadK (Extend (Local j (Op f))))).trans
        ((hReadK (Extend (Local j (Op f)))).filter_mono
          (ae_mono (Measure.restrict_mono_set (volume : Measure Eu) hWK)))
    have hbGet (f : L) : (fun x => ZeroChange x (Base f x)) =ᵐ[mW] get j (Op f) := by
      filter_upwards [hb f, hPhysical (Local j (Op f)), ae_restrict_mem hW.measurableSet]
        with x hbx hp hx
      change ZeroChange x (Base f x) = get j (Op f) x
      rw [hbx, hp (hpEnd x hx), hFrame x hx]
      simp only [get, dite_eq_left (hpEnd x hx)]
    obtain ⟨R, hR⟩ := boundedIsometricRead Base ZeroChange (fun f => by
      obtain ⟨v, hv⟩ := hex f
      exact ⟨v, hv.trans (hbGet f).symm⟩)
    exact ⟨R, fun f => (hR f).trans (hbGet f)⟩
  run_tac liftM (recordBoundary "SAME_FLAT_VALUES_AND_LOADS")
  obtain ⟨r, R, χ, η, hr, hrR, hQ, hQW, hχ, hη, hOne, hNested, hχQ, hηQ,
    ReadQ, Rloc, hReadQ, hSupport, hReturn⟩ :=
    OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return.same_regular_physical_green_solution_returns_to_the_actual_localized_h2_domain
      S hGeom hAdj hTan a x₀ W hW hxW hWU X hX gram lower zero hGram hGramPos hLower hZero
  let Q := Metric.closedBall x₀ R
  let Phys := C0.source ∩ C0 ⁻¹' Q
  let Wide := toAmbient '' Metric.ball x₀ r
  have hQU : Q ⊆ U := hQW.trans hWU
  have hQt : Q ⊆ C0.target := hQU.trans hUt
  have hSmall : Metric.ball x₀ r ⊆ Q :=
    (Metric.ball_subset_ball hrR.le).trans Metric.ball_subset_closedBall
  have hImage {A : Set Eu} (hA : A ⊆ C0.target) : C0.source ∩ C0 ⁻¹' A = C0.symm '' A := by
    ext p
    constructor
    · rintro ⟨hp, hpa⟩
      exact ⟨C0 p, hpa, C0.left_inv hp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨C0.map_target (hA hx), by change C0 (C0.symm x) ∈ A; rwa [C0.right_inv (hA hx)]⟩
  have hPhysImage : Phys = C0.symm '' Q := hImage hQt
  have hPhys : IsCompact Phys := by
    rw [hPhysImage]
    exact hQ.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt)
  have hPhysEnd : Phys ⊆ region e := by
    rw [hPhysImage]
    rintro p ⟨x, hx, rfl⟩
    exact hpEnd x (hQW hx)
  have hWideImage : Wide = (Subtype.val : P → M) '' (C0.symm '' Metric.ball x₀ r) := by
    change ((Subtype.val : P → M) ∘ (C0.symm : Eu → P)) '' Metric.ball x₀ r = _
    rw [Set.image_image]
    rfl
  have hWide : IsOpen Wide := by
    rw [hWideImage, ← hImage (hSmall.trans hQt)]
    exact G.complementOpen.2.isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpen_extChartAt_preimage' a Metric.isOpen_ball)
  have haWide : a.val ∈ Wide :=
    ⟨x₀, Metric.mem_ball_self hr, congrArg Subtype.val (C0.left_inv (mem_extChartAt_source a))⟩
  have hWideQ : Wide ⊆ toAmbient '' Q := image_mono hSmall
  let cutIn : P → ℝ := C0.source.indicator (χ ∘ C0)
  have hCutRead (p : P) (hp : p ∈ C0.source) : cutIn p = χ (C0 p) :=
    indicator_of_mem hp _
  have hCutZero (p : P) (hp : p ∉ Phys) : cutIn p = 0 := by
    by_cases hs : p ∈ C0.source
    · rw [hCutRead p hs]
      exact image_eq_zero_of_notMem_tsupport (fun hx => hp ⟨hs, show C0 p ∈ Q from interior_subset (hχQ hx)⟩)
    · exact indicator_of_notMem hs _
  have hCutSupp : tsupport cutIn ⊆ Phys :=
    closure_minimal (fun p hp => by
      by_contra hn
      exact hp (hCutZero p hn)) hPhys.isClosed
  have hCutCompact : HasCompactSupport cutIn :=
    hPhys.of_isClosed_subset (isClosed_tsupport _) hCutSupp
  have hCutSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ cutIn := by
    intro p
    by_cases hp : p ∈ C0.source
    · have hcOn : ContMDiffOn (𝓡 4) (𝓡 4) ∞ C0 C0.source := by
        simpa only [← extChartAt_source (𝓡 4)] using
          (show ContMDiffOn (𝓡 4) (𝓡 4) ∞ C0 (chartAt Eu a).source from contMDiffOn_extChartAt)
      have hc := hcOn.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hp)
      have hv := hχ.contMDiff.contMDiffAt.comp p hc
      exact hv.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extChartAt_source a).mem_nhds hp] with q hq
        exact hCutRead q hq)
    · have hne : p ∉ Phys := fun h => hp h.1
      exact contMDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [hPhys.isClosed.isOpen_compl.mem_nhds hne] with q hq
        exact hCutZero q hq)
  let Cut : M → ℝ := Function.extend (Subtype.val : P → M) cutIn 0
  have hCut : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Cut :=
    ContMDiff.extend_zero (U := G.complementOpen) hCutCompact hCutSmooth
  have hCutVal (p : P) : Cut p.val = cutIn p :=
    Subtype.val_injective.extend_apply _ _ p
  have hCutSupp' : tsupport Cut ⊆ toAmbient '' Q := by
    rintro p hp
    obtain ⟨q, hq, rfl⟩ := hCutCompact.tsupport_extend_zero_subset continuous_subtype_val hp
    have hqQ := hCutSupp hq
    exact ⟨C0 q, hqQ.2, congrArg Subtype.val (C0.left_inv hqQ.1)⟩
  have hCutCompact' : HasCompactSupport Cut :=
    (hQ.image_of_continuousOn (continuous_subtype_val.comp_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt))).of_isClosed_subset
        (isClosed_tsupport _) hCutSupp'
  have hCutOne (p : M) (hp : p ∈ Wide) : Cut p = 1 := by
    obtain ⟨x, hx, rfl⟩ := hp
    have ht := hQt (hSmall hx)
    change Cut (C0.symm x).val = 1
    rw [hCutVal, hCutRead _ (C0.map_target ht), C0.right_inv ht]
    exact hOne x hx
  obtain ⟨Qb, χb, ηb, bump, _, Plate, hQb, hQbW, hQbWide, hχb, hηb, hχbRange,
    _, _, hχbQ, hKsupp, _, hBump, _, hRange, hBumpSupp, _, _, hPlate, haPlate,
    hPlateK, hPlateOne, hLifts⟩ :=
    OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads.same_regular_chart_yields_nested_physical_bumps_with_every_actual_native_lift
      S a Wide W hWide haWide hW hxW
  let Ksupp := toAmbient '' tsupport χb
  have hKWide : Ksupp ⊆ Wide := (image_mono (hχbQ.trans interior_subset)).trans hQbWide
  have hBumpCompact : HasCompactSupport bump :=
    hKsupp.of_isClosed_subset (isClosed_tsupport _) hBumpSupp
  refine ⟨r, R, χ, η, hr, hrR, hQ, hQU, hχ, hη, hOne, hNested, hχQ, hηQ,
    hPhys.isClosed, hPhysEnd, hWide, haWide, hWideQ,
    Cut, bump, Plate, Ksupp, hCut.continuous, hCutCompact', hCutSupp',
    (fun p hp => (hCutVal p).trans (hCutRead p hp)), hCutOne,
    hPlate, haPlate, hPlateK, hKsupp, hKWide, hBump.continuous, hBumpCompact,
    (fun p => (hRange p).1), hPlateOne, hBumpSupp,
    hBump.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)),
    (fun t => ⟨(hLifts t).1, fun k => ((hLifts t).2.2.1 k).1⟩), ?_⟩
  run_tac liftM (recordBoundary "NATIVE_CUT_AND_PHYSICAL_BUMP")
  obtain ⟨_, _, _, _, hKsm, _, _, _, _, _, _, _, _, _, hKInvU, _⟩ :=
    OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell.the_same_actual_regular_scalar_chart_selects_its_normalized_physical_cell
      S hGeom hφSmooth hφPos a
  have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => mi (gram x) i j) W := by
    have hKij : ContDiffOn ℝ ∞ (fun x =>
        (fun i' j' : Fin 4 => ∑ l : Fin 4,
          (ChartSmoothMetricFrame.frameCoeff g a x l).ofLp i' *
          (ChartSmoothMetricFrame.frameCoeff g a x l).ofLp j' : Matrix (Fin 4) (Fin 4) ℝ) i j) U :=
      (contDiffOn_pi.mp ((contDiffOn_pi.mp hKsm) i)) j
    exact (hKij.mono hWU).congr fun x hx =>
      (congrFun (congrFun (hKInvU x (hWU hx)) i) j).symm
  have hDerivative (i : Fin 4) {v : Eu → W0} (h : ContDiff ℝ ∞ v ∧ HasCompactSupport v) :
      ContDiff ℝ ∞ (D i v) ∧ HasCompactSupport (D i v) := by
    refine ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
    apply (h.2.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    change fderiv ℝ v x ≠ 0
    intro hz
    apply hx
    change fderiv ℝ v x (dir i) = 0
    rw [hz, zero_apply]
  have hAdjointSmooth {A : Eu → W0 →L[ℝ] W0} (hA : ContDiffOn ℝ ∞ A W) :
      ContDiffOn ℝ ∞ (fun x => (A x).adjoint) W :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := W0) (F := W0)).contDiff.comp_contDiffOn hA
  have sumMem (s : Finset (Fin 4)) (f : Fin 4 → Eu → W0)
      (hf : ∀ i, MemLp (f i) 2 mW) : MemLp (fun x => ∑ i ∈ s, f i x) 2 mW := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change MemLp (0 : Eu → W0) 2 mW
      exact MemLp.zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      change MemLp (f i + fun x => ∑ j ∈ s, f j x) 2 mW
      exact (hf i).add ih
  have hQmem (v : Eu → W0) (hv : Test v) : MemLp (Qflat v) 2 mW := by
    have hLeading (i j : Fin 4) :
        MemLp (D j (D i (fun y => mi (gram y) i j • v y))) 2 mW := by
      have hA : ContDiffOn ℝ ∞
          (fun y => mi (gram y) i j • ContinuousLinearMap.id ℝ W0) W :=
        (hInv i j).smul contDiffOn_const
      have hp := compactSmoothProduct hW hv.1 hv.2.1 hv.2.2 hA
      have hp' : ContDiff ℝ ∞ (fun y => mi (gram y) i j • v y) ∧
          HasCompactSupport (fun y => mi (gram y) i j • v y) := by
        simpa only [smul_apply, ContinuousLinearMap.id_apply] using hp
      have hd := hDerivative j (hDerivative i hp')
      exact hd.1.continuous.memLp_of_hasCompactSupport hd.2
    have hMiddle (i : Fin 4) : MemLp (D i (fun y => (lower i y).adjoint (v y))) 2 mW := by
      have hd := hDerivative i (compactSmoothProduct hW hv.1 hv.2.1 hv.2.2 (hAdjointSmooth (hLower i)))
      exact hd.1.continuous.memLp_of_hasCompactSupport hd.2
    have hLast := compactSmoothProduct hW hv.1 hv.2.1 hv.2.2 (hAdjointSmooth hZero)
    have hFirst := sumMem Finset.univ _ (fun j => sumMem Finset.univ _ (fun i => hLeading i j))
    exact (hFirst.neg.sub (sumMem Finset.univ _ hMiddle)).add
      (hLast.1.continuous.memLp_of_hasCompactSupport hLast.2)
  have hInput (j : Fin 2) :
      ∃ Input : L →L[ℝ] (LW × (LW × (Fin 4 → LW))),
        ∀ f,
          (fun x => (Input f).1 x) =ᵐ[mW] get j (T0 f) ∧
          (∀ v, Test v →
            (∫ x : Eu, inner ℝ ((Input f).1 x) (Qflat v x) ∂mW) =
              ∫ x : Eu, inner ℝ ((Input f).2.1 x) (v x) ∂mW) ∧
          ∀ i v, Test v →
            (∫ x : Eu, inner ℝ ((Input f).2.2 i x) (v x) ∂mW) =
              -(∫ x : Eu, inner ℝ ((Input f).1 x) (D i v x) ∂mW) := by
    obtain ⟨Value, hValue⟩ := hBuild j T0 (fun f => by
      obtain ⟨u, _, _, hu, _⟩ := hInputs f j
      exact ⟨u, hu⟩)
    obtain ⟨Load, hLoad⟩ := hBuild j Bop (fun f => by
      obtain ⟨_, y, _, _, hy, _⟩ := hInputs f j
      exact ⟨y, hy⟩)
    have hG (f : L) :
        (∀ v, Test v →
          (∫ x : Eu, inner ℝ (Value f x) (Qflat v x) ∂mW) =
            ∫ x : Eu, inner ℝ (Load f x) (v x) ∂mW) ∧
        ∃ du : Fin 4 → LW, ∀ i v, Test v →
          (∫ x : Eu, inner ℝ (du i x) (v x) ∂mW) =
            -(∫ x : Eu, inner ℝ (Value f x) (D i v x) ∂mW) := by
      obtain ⟨u, y, du, hu, hy, hGreenEq, hWeak⟩ := hInputs f j
      have hu' : u = Value f := Lp.ext (hu.trans (hValue f).symm)
      have hy' : y = Load f := Lp.ext (hy.trans (hLoad f).symm)
      rw [hu', hy'] at hGreenEq
      rw [hu'] at hWeak
      exact ⟨hGreenEq, du, hWeak⟩
    obtain ⟨Input, hData, _⟩ :=
      OriginalASDExactFlatGreenInputsGiveOneBoundedLocalJetMap.the_same_flat_green_values_and_four_weak_derivatives_give_one_bounded_input
        W0 L W hW Value Load Qflat hQmem hG
    refine ⟨Input, fun f => ?_⟩
    obtain ⟨hU, hY, hGf, hJf⟩ := hData f
    rw [← hU, ← hY] at hGf
    rw [← hU] at hJf
    exact ⟨by rw [hU]; exact hValue f, hGf, hJf⟩
  choose Input hInput using hInput
  run_tac liftM (recordBoundary "SAME_FOUR_WEAK_JETS")
  let Return : Fin 2 → L →L[ℝ] X := fun j => Rloc.comp (Input j)
  obtain ⟨ChangeQ, hChangeQ, hReadPhysical⟩ :=
    OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet.the_same_regular_h2_read_identifies_the_exact_completed_physical_zero_jet
      S hGeom a Q hQ hQU
  have hChangeQeq (x : Eu) (hx : x ∈ Q) (c : Color) :
      ChangeQ x ((ColorFrame ⟨C0.symm x, hpEnd x (hQW hx)⟩).symm c) = Change x c := by
    exact hFrameFor x (hQW hx) (ChangeQ x) (fun v => hChangeQ x v (hQU hx)) c
  obtain ⟨_, hZeroPhysical⟩ := hReadPhysical X hX ReadQ (fun s x hx => (hReadQ s x hx).1)
  have hGlobal (j : Fin 2) (f : L) :
      (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[μp]
        fun p => Cut p.val • Extend (Local j (T0 f)) p := by
    let v := fun p : P => Cut p.val • Extend (Local j (T0 f)) p
    have hv : MemLp v 2 μp := by
      let u := Extend (Local j (T0 f))
      obtain ⟨b, hb⟩ :=
        hCutCompact'.exists_bound_of_continuousOn hCut.continuous.continuousOn
      have hBound (p : M) : ‖Cut p‖ ≤ max b 0 := by
        by_cases hp : p ∈ tsupport Cut
        · exact (hb p hp).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
          exact le_max_right _ _
      have hu := Lp.memLp u
      have hs : MemLp (fun p : P => max b 0 • u p) 2 μp := by
        change MemLp ((max b 0 • ContinuousLinearMap.id ℝ Z0) ∘ (fun p : P => u p)) 2 μp
        exact (max b 0 • ContinuousLinearMap.id ℝ Z0).comp_memLp' hu
      have hCont : Continuous (fun p : P => Cut p.val) :=
        hCut.continuous.comp continuous_subtype_val
      have hCutMeas : AEStronglyMeasurable (fun p : P => Cut p.val) μp :=
        hCont.aestronglyMeasurable
      refine hs.mono (hCutMeas.smul hu.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      change ‖Cut p.val • u p‖ ≤ ‖max b 0 • u p‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right b 0)]
      exact mul_le_mul_of_nonneg_right (hBound p.val) (norm_nonneg _)
    have hflat := hReturn (Input j f).1 (Input j f).2.1 (Input j f).2.2
      (hInput j f).2.1 (hInput j f).2.2
    have hqmeas : MeasurableSet Q := hQ.measurableSet
    let mQ := (volume : Measure Eu).restrict Q
    have hμ : mQ ≤ mW := Measure.restrict_mono_set _ hQW
    have hOn : (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[μp.restrict Phys] v := by
      apply (hZeroPhysical (Return j f) v hv).mp
      filter_upwards [hflat, (hInput j f).1.filter_mono (ae_mono hμ),
        (hPhysical (Local j (T0 f))).filter_mono (ae_mono hμ), ae_restrict_mem hqmeas]
        with x hfx hix hpx hx
      change (ReadQ (Return j f)).1 x = ChangeQ x (v (C0.symm x))
      have ht := hQt hx
      have he := hpEnd x (hQW hx)
      rw [show Return j f = Rloc (Input j f) from rfl, hfx, hix]
      change χ x • get j (T0 f) x = ChangeQ x
        (Cut (C0.symm x).val • Extend (Local j (T0 f)) (C0.symm x))
      rw [hCutVal, hCutRead _ (C0.map_target ht), C0.right_inv ht, map_smul, hpx he, hChangeQeq x hx]
      rw [show get j (T0 f) x = _ from dite_eq_left he]
    have hOff : (fun p : P => (Return j f).val.ofLp 0 p) =ᵐ[μp.restrict Physᶜ] v := by
      filter_upwards [hSupport (Input j f) 0, ae_restrict_mem hPhys.isClosed.measurableSet.compl]
        with p hp hn
      change (Rloc (Input j f)).val.ofLp 0 p = Cut p.val • Extend (Local j (T0 f)) p
      rw [hp, hCutVal, hCutZero p hn, zero_smul]
    exact ae_of_ae_restrict_of_ae_restrict_compl Phys hOn hOff
  refine ⟨Return, hGlobal, ?_, fun j f k => hSupport (Input j f) k⟩
  intro j f
  have hWideP : IsOpen {p : P | p.val ∈ Wide} :=
    hWide.preimage (show Continuous (Subtype.val : P → M) from continuous_subtype_val)
  have hMeas : MeasurableSet {p : P | p.val ∈ Wide} := hWideP.measurableSet
  filter_upwards [(hGlobal j f).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem hMeas] with p hp hw
  rwa [hCutOne p.val hw, one_smul] at hp

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeRegularPatchReturnsTheExactPhysicalEndValue
