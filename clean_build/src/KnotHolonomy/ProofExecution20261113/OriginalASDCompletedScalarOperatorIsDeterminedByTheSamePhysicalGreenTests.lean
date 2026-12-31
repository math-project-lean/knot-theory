import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorIsTheSameLiteralLocalJetEvaluation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1321:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2e97486c352b_B1321_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open _root_.Topology
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

set_option linter.style.haveILetI false in
private theorem actual_metric_volume_locally_finite
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ → IsLocallyFiniteMeasure μ := by
  let := G.ambientCharts
  let := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ
  refine ⟨fun q => ?_⟩
  let c := extChartAt (𝓡 4) q
  have hTarget := isOpen_extChartAt_target (I := 𝓡 4) q
  have hSource := isOpen_extChartAt_source (I := 𝓡 4) q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hz : c q ∈ c.target := c.map_source hq
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hTarget (c q) hz
  let C := Metric.closedBall (c q) (ε / 2)
  have hC : C ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
  have hCcompact : IsCompact C := isCompact_closedBall _ _
  have hCn : C ∈ 𝓝 (c q) := Metric.closedBall_mem_nhds _ (half_pos hε)
  let U := c.source ∩ c ⁻¹' C
  have hU : U ∈ 𝓝 q := inter_mem (hSource.mem_nhds hq)
    (((continuousOn_extChartAt (I := 𝓡 4) q q hq).continuousAt
      (hSource.mem_nhds hq)).preimage_mem_nhds hCn)
  let ρ := AdjointCoordinateDensity.density G g q
  have hρ := (AdjointCoordinateDensity.density_contDiffOn (G := G) g q).continuousOn
  obtain ⟨B,hB⟩ := hCcompact.bddAbove_image (hρ.mono hC)
  have hBound (z : (Model 4)) (hx : z ∈ C) : ρ z ≤ B := hB ⟨z,hx,rfl⟩
  let η := (volume : Measure (Model 4)).restrict c.target
  let w : (Model 4) → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  have hMap : Measure.map c (μ.restrict c.source) = η.withDensity w := by
    have h := MetricVolumeChartRestriction.metricVolume_map_restrict_open (G := G)
      g q μ hμ c.target hTarget Subset.rfl
    change Measure.map c (μ.restrict (c.source ∩ c ⁻¹' c.target)) = η.withDensity w at h
    have heq : c.source ∩ c ⁻¹' c.target = c.source :=
      inter_eq_left.mpr fun _ hp => c.map_source hp
    rwa [heq] at h
  have hmc := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) q μ
  have hRead : μ U = (η.withDensity w) C := by
    rw [← hMap, Measure.map_apply_of_aemeasurable hmc Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply' hSource.measurableSet, inter_comm]
  refine ⟨U,hU,?_⟩
  rw [hRead, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  have hLE : (∫⁻ z in C, w z ∂η) ≤ ∫⁻ _ in C, ENNReal.ofReal B ∂η := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet (μ := η)] with z h
    exact ENNReal.ofReal_le_ofReal (hBound z h)
  exact hLE.trans_lt (by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_le_self (μ := (volume : Measure (Model 4))) (s := c.target) C).trans_lt
        hCcompact.measure_lt_top))

set_option linter.style.haveILetI false in
private theorem native_scalar_delta_agrees_on_smooth_tensor_germs
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T T' : ASDAdjoint.CovariantTensor E 0)
      (_ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (_ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T')
      (q : ASDGeometry.Complement G),
      (∀ᶠ p in 𝓝 q, T p = T' p) → scalarNativeDeltaCore E J g A D T q 0 = scalarNativeDeltaCore E J g A D T' q 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D T T' hT hT' q hGerm
  let P := ASDGeometry.Complement G
  let F := ASDAdjoint.AdjointModel
  let vfields := CovariantSobolev.VectorField (n := 4) (M := P)
  let σ : ASDAdjoint.Section E := fun p => T p 0
  let τ : ASDAdjoint.Section E := fun p => T' p 0
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hτ : ASDAdjoint.SmoothSection E J τ := original_smooth_scalar_tensor_has_smooth_native_section E J T' hT'
  have hFirstGerm : ∀ᶠ p in 𝓝 q, D.val σ p = D.val τ p :=
    hGerm.eventually_nhds.mono fun p hp =>
      D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hσ p).mdifferentiableAt (by simp)) ((hτ p).mdifferentiableAt (by simp))
        univ_mem (hp.mono fun x hx => DFunLike.congr_fun hx 0)
  have hσAt (w : ASDAdjoint.Section E) (hw : ASDAdjoint.SmoothSection E J w) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] F)) ∞
        (fun p => (⟨p,D.val w p⟩ : TotalSpace (Model 4 →L[ℝ] F)
          (fun p : P => TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p))) := by
    apply contMDiffOn_univ.mp
    exact D.property.1.contMDiff.contMDiff (σ := w) (by simpa using hw.contMDiffOn)
  have hFirst (R : ASDAdjoint.CovariantTensor E 0) (Z : Fin 1 → vfields) :
      CovariantSobolev.iteratedCovariantJet F g D.val R 1 Z =
        fun p => D.val (fun x => R x 0) p (Z 0 p) := by
    funext p
    simp [CovariantSobolev.iteratedCovariantJet, CovariantSobolev.covariantStep, CovariantSobolev.tensorRank]
    apply congrArg (fun s : ASDAdjoint.Section E => D.val s p (Z 0 p))
    funext x
    exact congrArg (R x) (Subsingleton.elim _ _)
  have hSecond (v : Fin 2 → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt F g D.val T 2 q v = CovariantSobolev.jetAt F g D.val T' 2 q v := by
    let X : Fin 2 → vfields := fun i => FiberBundle.extend (Model 4) (v i)
    let Y : vfields := X 1
    have hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) P)) q :=
      FiberBundle.contMDiffAt_extend (𝓡 4) (Model 4) (v 1)
    have hFirstEvalGerm : ∀ᶠ p in 𝓝 q, D.val σ p (Y p) = D.val τ p (Y p) :=
      hFirstGerm.mono fun p hp => DFunLike.congr_fun hp (Y p)
    have hSecondValue :
        D.val (fun p => D.val σ p (Y p)) q = D.val (fun p => D.val τ p (Y p)) q :=
      D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((hσAt σ hσ q).clm_bundle_apply hY).mdifferentiableAt (by simp))
        (((hσAt τ hτ q).clm_bundle_apply hY).mdifferentiableAt (by simp))
        univ_mem hFirstEvalGerm
    change CovariantSobolev.covariantStep F g D.val 1
      (CovariantSobolev.iteratedCovariantJet F g D.val T 1) X q =
        CovariantSobolev.covariantStep F g D.val 1
          (CovariantSobolev.iteratedCovariantJet F g D.val T' 1) X q
    simp only [CovariantSobolev.covariantStep, hFirst]
    apply congrArg₂ (· - ·)
    · exact DFunLike.congr_fun hSecondValue (X 0 q)
    · apply Finset.sum_congr rfl
      intro i _
      exact DFunLike.congr_fun hFirstGerm.self_of_nhds _
  change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
    CovariantSobolev.jetAt F g D.val T 2 q
      ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
    -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
    CovariantSobolev.jetAt F g D.val T' 2 q
      ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j])
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg ((CovariantSobolev.metricGram g q)⁻¹ i j • ·) (hSecond _)

run_cmd recordBoundary "METRIC_VOLUME_AND_DELTA_LOCALITY"

private theorem smooth_cutoff_near_compact
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P]
    {K U : Set P} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η ∧
      (∀ᶠ p in 𝓝ˢ K, η p = 1) ∧ (∀ p, η p ∈ Icc 0 1) ∧
      ∃ C : Set P, IsCompact C ∧ C ⊆ U ∧ ∀ p ∉ C, η p = 0 := by
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  obtain ⟨V,hV,hKV,hVU,hCV⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨η,hOne,hZero,hBound⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 4) (n := (⊤ : ℕ∞))
      hK.isClosed (by rwa [hV.interior_eq])
  exact ⟨η,η.contMDiff,hOne,hBound,closure V,hCV,hVU,
    fun p hp => hZero p (fun hv => hp (subset_closure hv))⟩

private theorem integral_inner_toLp
    {P Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {μ : Measure P} (a : Lp Z 2 μ) {v : P → Z} (hv : MemLp v 2 μ) :
    inner ℝ a (hv.toLp v) = ∫ p, inner ℝ (a p) (v p) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with p hp
  rw [hp]

private theorem equal_of_agree_on_dense
    {A X : Type*} [TopologicalSpace X] {i : A → X} (hi : DenseRange i)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a, f (i a) = g (i a)) (x : X) : f x = g x := by
  have hs : IsClosed {x | f x = g x} := isClosed_eq hf hg
  exact closure_minimal (by rintro _ ⟨a,rfl⟩; exact hfg a) hs (hi x)

private theorem dense_submodule_inclusion
    {A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (core : A → X)
    (hY : (Y : Set X) = closure (range core)) :
    DenseRange (fun a => (⟨core a, by change core a ∈ (Y : Set X); rw [hY]; exact subset_closure (mem_range_self a)⟩ : Y)) := by
  let i : A → Y := fun a => ⟨core a, by change core a ∈ (Y : Set X); rw [hY]; exact subset_closure (mem_range_self a)⟩
  intro y
  change y ∈ closure (range i)
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (y : X) ∈ closure (Subtype.val '' range i)
  rw [← range_comp]
  change (y : X) ∈ closure (range core)
  rw [← hY]
  exact y.property

private theorem memLp_of_compact_norm
    {P Z : Type*} [TopologicalSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Z] {μ : Measure P} [IsLocallyFiniteMeasure μ]
    {v : P → Z} (hm : AEStronglyMeasurable v μ)
    (hn : Continuous (fun p => ‖v p‖)) {K : Set P} (hK : IsCompact K)
    (hz : ∀ p ∉ K, v p = 0) : MemLp v 2 μ := by
  have hKm := hK.isClosed.measurableSet
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  obtain ⟨C,hC⟩ := hK.bddAbove_image hn.continuousOn
  have hr : MemLp v 2 (μ.restrict K) := MemLp.of_bound (hm.mono_measure Measure.restrict_le_self) C
    (by
      filter_upwards [ae_restrict_mem hKm (μ := μ)] with p hp
      exact hC ⟨p,hp,rfl⟩)
  have heq : K.indicator v = v := by
    funext p
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, hz p hp]
  rwa [← heq, memLp_indicator_iff_restrict hKm]

private theorem scaled_memLp
    {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure P} (z : Lp Z 2 μ) {η : P → ℝ} (hm : Measurable η)
    (hη : ∀ p, η p ∈ Icc 0 1) : MemLp (fun p => η p • z p) 2 μ := by
  refine (Lp.memLp z).of_le (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z)) ?_
  filter_upwards [] with p
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη p).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hη p).2

run_cmd recordBoundary "COMPACT_CUTOFF_AND_HILBERT_PAIRING"


theorem the_actual_completed_scalar_operator_agrees_with_its_physical_weak_form_on_each_open_set :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
    ∀ (N0 : X →L[ℝ] Y),
      (∀ a : Core 2, ∃ b : Core 0,
        b.val.val = (fun p => (S.weight p)⁻¹ • scalarNativeDeltaCore E J g Aref Dref
          (fun q => S.weight q • a.val.val q) p) ∧
        ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 b) →
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Z := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 0;
  let b := ASDDomains.coefficientBasis;
  let val := fun (v : Tensor) (p : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b (v p) : Z);
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let adjTest := fun (v : Tensor) (p : P) =>
    φ p • Δ (fun q => (φ q)⁻¹ • v q) p;
  let Test := fun (U : Set P) (v : Tensor) =>
    CovariantSobolev.SmoothTensor ad v ∧
    ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0;
  (∀ (U : Set P), IsOpen U → ∀ (v : Tensor), Test U v →
    MemLp (val v) 2 μ ∧ MemLp (val (adjTest v)) 2 μ ∧ Test U (adjTest v) ∧
    ∀ x : X,
      let out := fun p : P => (N0 x).val.ofLp 0 p;
      let inp := fun p : P => x.val.ofLp 0 p;
      (∫ p : P, inner ℝ (out p) (val v p) ∂μ) =
        ∫ p : P, inner ℝ (inp p) (val (adjTest v) p) ∂μ) ∧
  ∀ (U : Set P), IsOpen U → ∀ (x : X) (y : Y),
    (∀ (v : Tensor), Test U v →
      (∫ p : P, inner ℝ (y.val.ofLp 0 p) (val v p) ∂(Measure.restrict μ U)) =
        ∫ p : P, inner ℝ (x.val.ofLp 0 p) (val (adjTest v) p) ∂(Measure.restrict μ U)) →
    (fun p : P => (N0 x).val.ofLp 0 p) =ᵐ[Measure.restrict μ U]
      fun p : P => y.val.ofLp 0 p

:= by
  classical
  intro K disk ν omega S G P V M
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
  intro E J g Aref Dref ad hGeom reducible hW
  intro Adj Tan AdjMap TanMap adjPreferred tanFixed hPreferred hTangent
  intro μ Core Native Jet coreJet X Y hX hY N0 hN0 Tensor Z b val Δ φ adjTest Test
  letI : BorelSpace P := ⟨rfl⟩
  letI : IsLocallyFiniteMeasure μ := actual_metric_volume_locally_finite g μ hGeom.volume
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hφinv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (φ p)⁻¹) :=
    hφ.inv₀ (fun p => ne_of_gt (hW.1.2.1 p).1)
  have hWeighted (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) :
      CovariantSobolev.SmoothTensor ad (fun p => f p • T p) :=
    original_smooth_scalar_mul_tensor E J f hf 0 T hT
  have hValSMul (T : Tensor) (f : P → ℝ) (p : P) :
      val (fun q => f q • T q) p = f p • val T p :=
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b).map_smul _ _
  have hValZero (T : Tensor) {p : P} (hp : T p = 0) : val T p = 0 := by
    change (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b) (T p) = 0
    rw [hp,map_zero]
  have hValInner (T W : Tensor) (p : P) :
      inner ℝ (val T p) (val W p) = inner ℝ (T p 0) (W p 0) := by
    let I := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b
    calc
      _ = inner ℝ (I (T p 0)) (I (W p 0)) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique]
        apply Finset.sum_congr rfl
        intro i hi
        apply congrArg₂ (inner ℝ)
        all_goals
          change CovariantSobolev.metricFiberCoefficient ad (V := Adj) b p (_ : Adj p) i =
            CovariantSobolev.metricFiberCoefficient ad (V := Adj) b p (_ : Adj p) i
          apply congrArg (fun w : Adj p => CovariantSobolev.metricFiberCoefficient ad b p w i)
          apply congrArg
          exact Subsingleton.elim _ _
      _ = _ := I.inner_map_map _ _
  have hJet (T : Tensor) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 = val T := by
    funext p
    have hJ : CovariantSobolev.jetAt ad g Dref.val T 0 p = fun x => T p x := by
      funext x
      simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
      rfl
    rw [LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val b
      (fun _ => 1) T 0 p (T p) hJ]
    simp only [one_smul,CFCMetricReadout.originalTensorReadout_full_value]
    rfl
  have hCore (k : ℕ) (a : Core k) :
      (fun p => (coreJet k a).ofLp 0 p) =ᵐ[μ] val a.val.val := by
    have h := (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    apply h.trans
    filter_upwards [] with p
    exact congrFun (hJet a.val.val) p
  have hSmoothZero : CovariantSobolev.SmoothTensor ad (0 : Tensor) :=
    CovariantSobolev.SmoothTensor_zero ad 0
  have hDeltaZero (p : P) : Δ (0 : Tensor) p = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val (0 : Tensor) 2 p
        ![CovariantSobolev.tangentFrame p i,CovariantSobolev.tangentFrame p j]) = 0
    simp only [CovariantSobolev.jetAt_zero,smul_zero,Finset.sum_const_zero,neg_zero]
  have hDeltaSupport (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      {C : Set P} (hC : IsClosed C) (hz : ∀ p ∉ C, T p = 0)
      (p : P) (hp : p ∉ C) : Δ T p = 0 := by
    have hEq : ∀ᶠ q in 𝓝 p, T q = (0 : Tensor) q := by
      filter_upwards [hC.isOpen_compl.eventually_mem hp] with q hq
      exact hz q hq
    have h := native_scalar_delta_agrees_on_smooth_tensor_germs E J g Aref Dref
      T 0 hT hSmoothZero p hEq
    change Δ T p 0 = Δ 0 p 0 at h
    rw [hDeltaZero] at h
    ext v
    have hv : v = 0 := Subsingleton.elim _ _
    simpa [hv] using h
  have hCompactVal (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      {C : Set P} (hC : IsCompact C) (hz : ∀ p ∉ C, T p = 0) :
      MemLp (val T) 2 μ := by
    have hm : Measurable (val T) := by
      change @Measurable P Z (borel P) _ (val T)
      rw [BorelSpace.measurable_eq (α := Z), ← hJet]
      simpa only [ad,g,Dref,b] using
        (OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
          S hPreferred hTangent 0 T hT (fun _ => 1) measurable_const 0)
    refine memLp_of_compact_norm hm.aestronglyMeasurable ?_ hC (fun p hp => hValZero T (hz p hp))
    have hNorm (p : P) : ‖val T p‖ = ‖T p 0‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa only [real_inner_self_eq_norm_sq] using hValInner T T p
    simp_rw [hNorm]
    have hσ : ASDAdjoint.SmoothSection E J (fun q => T q 0) :=
      original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hσc : Continuous (fun q : P => (⟨q,T q 0⟩ : TotalSpace ad Adj)) := hσ.continuous
    apply continuous_iff_continuousAt.mpr
    intro p
    let e := trivializationAt ad Adj p
    have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt ad Adj p
    have hOn : ContinuousOn (fun q : P => e (⟨q,T q 0⟩ : TotalSpace ad Adj)) e.baseSet :=
      e.continuousOn.comp hσc.continuousOn (fun q hq => e.mem_source.mpr hq)
    apply ((hOn.snd.norm).continuousAt (e.open_baseSet.mem_nhds hp)).congr
    filter_upwards [e.open_baseSet.eventually_mem hp] with q hq
    change ‖(e (⟨q,T q 0⟩ : TotalSpace ad Adj)).2‖ = ‖T q 0‖
    calc
      _ = ‖e.continuousLinearEquivAt ℝ q hq (T q 0)‖ :=
        congrArg norm (congrFun (e.continuousLinearEquivAt_apply ℝ q hq) (T q 0)).symm
      _ = _ := AdjointUnitaryFrame.trivialization_norm E J p q hq (T q 0)
  let zeroX : X →L[ℝ] Lp Z 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 3)).comp X.subtypeL
  let zeroY : Y →L[ℝ] Lp Z 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 1)).comp Y.subtypeL
  let iX : Core 2 → X := fun a => ⟨coreJet 2 a,by change coreJet 2 a ∈ (X : Set (Jet 2)); rw [hX]; exact subset_closure (mem_range_self a)⟩
  let iY : Core 0 → Y := fun a => ⟨coreJet 0 a,by change coreJet 0 a ∈ (Y : Set (Jet 0)); rw [hY]; exact subset_closure (mem_range_self a)⟩
  have hdX : DenseRange iX := dense_submodule_inclusion X (coreJet 2) hX
  have hdY : DenseRange iY := dense_submodule_inclusion Y (coreJet 0) hY
  have hSym (T W : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hW' : CovariantSobolev.SmoothTensor ad W)
      {C : Set P} (hC : IsCompact C) (hz : ∀ p ∉ C, W p = 0) :
      (∫ p, inner ℝ (Δ T p 0) (W p 0) ∂μ) =
        ∫ p, inner ℝ (T p 0) (Δ W p 0) ∂μ := by
    obtain ⟨η,hη,hOne,-,B,hB,-,hzη⟩ :=
      smooth_cutoff_near_compact hC isOpen_univ (Set.subset_univ C)
    let Tη : Tensor := fun p => η p • T p
    have hTη := hWeighted T hT η hη
    have hcW : IsCompact (closure {p : P | W p 0 ≠ 0}) :=
      hC.of_isClosed_subset isClosed_closure
        (closure_minimal (fun p hp => by by_contra h; exact hp (by rw [hz p h]; rfl)) hC.isClosed)
    have hcTη : IsCompact (closure {p : P | Tη p 0 ≠ 0}) :=
      hB.of_isClosed_subset isClosed_closure
        (closure_minimal (fun p hp => by by_contra h; exact hp (by simp [Tη,hzη p h])) hB.isClosed)
    have hEq (p : P) (hp : p ∈ C) : ∀ᶠ q in 𝓝 p, Tη q = T q := by
      have hOneAt := hOne.filter_mono (nhds_le_nhdsSet hp)
      filter_upwards [hOneAt] with q hq
      change η q = 1 at hq
      change η q • T q = T q
      rw [hq,one_smul]
    have hΔEq (p : P) (hp : p ∈ C) : Δ Tη p 0 = Δ T p 0 :=
      native_scalar_delta_agrees_on_smooth_tensor_germs E J g Aref Dref
        Tη T hTη hT p (hEq p hp)
    obtain ⟨-,-,hTW⟩ :=
      OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
        S hGeom S.reference Dref Tη W hTη hW' hcW
    obtain ⟨-,-,hWT⟩ :=
      OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
        S hGeom S.reference Dref W Tη hW' hTη hcTη
    calc
      _ = ∫ p, inner ℝ (Δ Tη p 0) (W p 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with p
        by_cases hp : p ∈ C
        · rw [hΔEq p hp]
        · simp [hz p hp]
      _ = ∫ p, inner ℝ (Δ W p 0) (Tη p 0) ∂μ := by
        rw [hTW,hWT]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p => real_inner_comm _ _)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [real_inner_comm (Δ W p 0)]
        by_cases hp : p ∈ C
        · rw [(hEq p hp).self_of_nhds]
        · simp [hDeltaSupport W hW' hC.isClosed hz p hp]
  run_tac do liftM (recordBoundary "CORE_GREEN_READY")
  have scalar_mul_zero_tensor (p : P) (a : ℝ) :
      a • (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan p) (Adj p)) = 0 := by
    apply ContinuousMultilinearMap.ext
    intro d
    change a • (0 : Adj p) = 0
    exact smul_zero a
  have green (U : Set P) (_hU : IsOpen U) (v : Tensor) (hv : Test U v) :
      MemLp (val v) 2 μ ∧ MemLp (val (adjTest v)) 2 μ ∧ Test U (adjTest v) ∧
      ∀ x : X, (∫ p, inner ℝ (zeroY (N0 x) p) (val v p) ∂μ) =
        ∫ p, inner ℝ (zeroX x p) (val (adjTest v) p) ∂μ := by
    obtain ⟨hvSmooth,C,hC,hCU,hvZero⟩ := hv
    let W : Tensor := fun p => (φ p)⁻¹ • v p
    have hW' := hWeighted v hvSmooth _ hφinv
    have hWzero (p : P) (hp : p ∉ C) : W p = 0 := by
      change (φ p)⁻¹ • v p = 0
      rw [hvZero p hp]
      exact scalar_mul_zero_tensor p ((φ p)⁻¹)
    have hΔW := original_scalar_native_delta_core_smooth E J g Aref Dref W hW'
    have hAdj : CovariantSobolev.SmoothTensor ad (adjTest v) := hWeighted _ hΔW φ hφ
    have hAdjZero (p : P) (hp : p ∉ C) : adjTest v p = 0 := by
      change φ p • Δ W p = 0
      rw [hDeltaSupport W hW' hC.isClosed hWzero p hp]
      exact scalar_mul_zero_tensor p (φ p)
    have hmV := hCompactVal v hvSmooth hC hvZero
    have hmA := hCompactVal (adjTest v) hAdj hC hAdjZero
    refine ⟨hmV,hmA,⟨hAdj,C,hC,hCU,hAdjZero⟩,fun x => ?_⟩
    rw [← integral_inner_toLp _ hmV,← integral_inner_toLp _ hmA]
    apply equal_of_agree_on_dense hdX
      (zeroY.continuous.comp N0.continuous |>.inner continuous_const)
      (zeroX.continuous.inner continuous_const) _ x
    intro a
    rw [integral_inner_toLp _ hmV,integral_inner_toLp _ hmA]
    obtain ⟨out,hOut,hN⟩ := hN0 a
    have hout : (fun p => zeroY (N0 (iX a)) p) =ᵐ[μ] val out.val.val := by
      change (fun p => (N0 (iX a)).val.ofLp 0 p) =ᵐ[μ] _
      rw [hN (iX a) rfl]
      exact hCore 0 out
    have hin : (fun p => zeroX (iX a) p) =ᵐ[μ] val a.val.val := hCore 2 a
    have outEq :
        (∫ p, inner ℝ (zeroY (N0 (iX a)) p) (val v p) ∂μ) =
          ∫ p, inner ℝ (val out.val.val p) (val v p) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hout] with p hp
      exact congrArg (fun z : Z => inner ℝ z (val v p)) hp
    have inEq :
        (∫ p, inner ℝ (zeroX (iX a) p) (val (adjTest v) p) ∂μ) =
          ∫ p, inner ℝ (val a.val.val p) (val (adjTest v) p) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hin] with p hp
      exact congrArg (fun z : Z => inner ℝ z (val (adjTest v) p)) hp
    change (∫ p, inner ℝ (zeroY (N0 (iX a)) p) (val v p) ∂μ) =
      ∫ p, inner ℝ (zeroX (iX a) p) (val (adjTest v) p) ∂μ
    rw [outEq,inEq]
    let T : Tensor := fun p => φ p • a.val.val p
    have hT := hWeighted a.val.val a.val.property.1 φ hφ
    calc
      _ = ∫ p, inner ℝ (Δ T p 0) (W p 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [hValInner,hOut]
        change inner ℝ ((φ p)⁻¹ • Δ T p 0) (v p 0) =
          inner ℝ (Δ T p 0) ((φ p)⁻¹ • v p 0)
        rw [real_inner_smul_left,real_inner_smul_right]
      _ = ∫ p, inner ℝ (T p 0) (Δ W p 0) ∂μ := hSym T W hT hW' hC hWzero
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [hValInner]
        change inner ℝ (φ p • a.val.val p 0) (Δ W p 0) =
          inner ℝ (a.val.val p 0) (φ p • Δ W p 0)
        rw [real_inner_smul_left,real_inner_smul_right]
  run_tac do liftM (recordBoundary "DENSE_CORE_GREEN")
  refine ⟨green,?_⟩
  intro U hU x y hWeak
  let z : Lp Z 2 μ := zeroY (N0 x - y)
  have hsub : (fun p => z p) =ᵐ[μ] fun p => zeroY (N0 x) p - zeroY y p := by
    rw [show z = zeroY (N0 x) - zeroY y from map_sub zeroY _ _]
    exact Lp.coeFn_sub _ _
  have globalAgreement (v : Tensor) (hv : Test U v) :
      (∫ p, inner ℝ (zeroY (N0 x) p) (val v p) ∂μ) =
        ∫ p, inner ℝ (zeroY y p) (val v p) ∂μ := by
    obtain ⟨-,-,hAdj,hG⟩ := green U hU v hv
    have hRestrict (T : Tensor) (hT : Test U T) (a : Lp Z 2 μ) :
        (∫ p, inner ℝ (a p) (val T p) ∂(μ.restrict U)) =
          ∫ p, inner ℝ (a p) (val T p) ∂μ := by
      obtain ⟨-,C,-,hCU,hz⟩ := hT
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      rw [hValZero T (hz p (fun h => hp (hCU h))),inner_zero_right]
    have hw := hWeak v hv
    change (∫ p, inner ℝ (zeroY y p) (val v p) ∂(μ.restrict U)) =
      ∫ p, inner ℝ (zeroX x p) (val (adjTest v) p) ∂(μ.restrict U) at hw
    rw [hRestrict v hv, hRestrict (adjTest v) hAdj] at hw
    exact (hG x).trans hw.symm
  have vanish (η : P → ℝ) (hη : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η)
      (hBound : ∀ p, η p ∈ Icc 0 1) {C : Set P} (hC : IsCompact C)
      (hCU : C ⊆ U) (hZero : ∀ p ∉ C, η p = 0) :
      ∀ᵐ p ∂μ, η p = 1 → z p = 0 := by
    have hm := scaled_memLp z hη.continuous.measurable hBound
    let zη : Lp Z 2 μ := hm.toLp (fun p => η p • z p)
    have hPair (w : Y) : inner ℝ zη (zeroY w) = 0 := by
      apply equal_of_agree_on_dense hdY (continuous_const.inner zeroY.continuous) continuous_const
        _ w
      intro a
      let v : Tensor := fun p => η p • a.val.val p
      have hv : Test U v :=
        ⟨hWeighted a.val.val a.val.property.1 η hη,C,hC,hCU,
          fun p hp => by simp [v,hZero p hp]⟩
      have hvMem := (green U hU v hv).1
      have hp (w : Y) :
          (∫ p, inner ℝ (zeroY w p) (val v p) ∂μ) =
            inner ℝ (zeroY w) (hvMem.toLp (val v)) := (integral_inner_toLp _ hvMem).symm
      have hG := globalAgreement v hv
      rw [hp,hp] at hG
      have hZ : inner ℝ z (hvMem.toLp (val v)) = 0 := by
        change inner ℝ (zeroY (N0 x - y)) (hvMem.toLp (val v)) = 0
        rw [map_sub,inner_sub_left,hG,sub_self]
      rw [L2.inner_def]
      rw [integral_inner_toLp _ hvMem] at hZ
      refine (integral_congr_ae ?_).trans hZ
      filter_upwards [hm.coeFn_toLp,hCore 0 a] with p hηp ha
      change zη p = η p • z p at hηp
      change zeroY (iY a) p = val a.val.val p at ha
      rw [hηp,ha,hValSMul,real_inner_smul_left,real_inner_smul_right]
    have hηz := L2.integrable_inner (𝕜 := ℝ) zη z
    have hnon : 0 ≤ᵐ[μ] fun p => inner ℝ (zη p) (z p) := by
      filter_upwards [hm.coeFn_toLp] with p hp
      change zη p = η p • z p at hp
      rw [hp,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact mul_nonneg (hBound p).1 (sq_nonneg _)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnon hηz).mp
      (by simpa only [L2.inner_def] using hPair (N0 x - y))
    filter_upwards [hzero,hm.coeFn_toLp] with p hp hηp hOne
    change zη p = η p • z p at hηp
    change inner ℝ (zη p) (z p) = 0 at hp
    rw [hηp,hOne,one_smul,real_inner_self_eq_norm_sq] at hp
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hp)
  have patches (p : U) : ∃ Vp : Set P, IsOpen Vp ∧ p.val ∈ Vp ∧
      ∀ᵐ q ∂μ, q ∈ Vp → z q = 0 := by
    obtain ⟨η,hη,hOne,hBound,C,hC,hCU,hZero⟩ :=
      smooth_cutoff_near_compact (K := {p.val}) isCompact_singleton hU
        (singleton_subset_iff.mpr p.property)
    obtain ⟨Vp,hVp,hpV,hEq⟩ := mem_nhdsSet_iff_exists.mp hOne
    exact ⟨Vp,hVp,hpV (mem_singleton p.val),
      (vanish η hη hBound hC hCU hZero).mono (fun q hq hqV => hq (hEq hqV))⟩
  choose patch hPatchOpen hPatchAt hPatchAE using patches
  obtain ⟨C,hC,hCU⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover patch
    hPatchOpen (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hPatchAt ⟨p,hp⟩⟩)
  letI : Countable C := hC.to_subtype
  have aeAll : ∀ᵐ p ∂μ, ∀ i : C, p ∈ patch i.val → z p = 0 :=
    ae_all_iff.mpr (fun i => hPatchAE i.val)
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [aeAll,hsub] with p ha hs hp
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hCU hp)
  have hz := ha ⟨i,hi⟩ hpi
  exact sub_eq_zero.mp (hs.symm.trans hz)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests
