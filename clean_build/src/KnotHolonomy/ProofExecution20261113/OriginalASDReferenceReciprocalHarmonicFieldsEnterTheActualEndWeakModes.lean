import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndLaplacianHasItsActualReciprocalWeightedSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorAndAngularJetsGiveTheSameSpectralGreenPairing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceReciprocalHarmonicFieldsEnterTheActualEndWeakModes

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1368:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1368_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_3c3ed1f3fb01_B1368_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"




open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.CovariantSobolev

set_option linter.style.haveILetI false in
private theorem first_tensor_eq_on
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T T' : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (hT' : SmoothTensor ASDAdjoint.AdjointModel T')
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      (∀ ⦃q⦄, q ∈ U → T q = T' q) →
      ∀ ⦃q⦄, q ∈ U → AdjointFirstCovariantTensor.firstTensor E J g D T hT q =
        AdjointFirstCovariantTensor.firstTensor E J g D T' hT' q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T T' hT hT' U hU hEq q hq
  apply ContinuousMultilinearMap.ext
  intro v
  let X : Fin (p+1) → VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => FiberBundle.extend (Model 4) (v i)
  have hx (i : Fin (p+1)) : X i q = v i := FiberBundle.extend_apply_self _ _
  have hX (i : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i)
  have hFields : (fun i => X i q) = v := funext hx
  rw [← hFields, ← AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D T hT q X hX,
    ← AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D T' hT' q X hX]
  let Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G) := fun i => X i.succ
  let F := fun x => T x (fun i => Y i x)
  let F' := fun x => T' x (fun i => Y i x)
  have hgerm : ∀ᶠ x in 𝓝 q, F x = F' x := by
    filter_upwards [hU.mem_nhds hq] with x hxu
    change T x _ = T' x _
    rw [hEq hxu]
  have hF := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y (fun i => hX i.succ)
  have hF' := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T' hT' q Y (fun i => hX i.succ)
  have hD : D F q = D F' q :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hF hF' Filter.univ_mem hgerm
  change D F q (X 0 q) - _ = D F' q (X 0 q) - _
  rw [hD]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change T q _ = T' q _
  rw [hEq hq]

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
private theorem native_delta_eq_on
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T T' : ASDAdjoint.CovariantTensor E 0)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (hT' : SmoothTensor ASDAdjoint.AdjointModel T')
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      (∀ ⦃q⦄, q ∈ U → T q = T' q) →
      ∀ ⦃q⦄, q ∈ U → scalarNativeDeltaCore E J g A D T q = scalarNativeDeltaCore E J g A D T' q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D T T' hT hT' U hU hEq
  let jet := fun k => AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
  let jet' := fun k => AdjointHigherCovariantJets.smoothJetTensor E J g A D T' hT' k
  have hj (k : ℕ) : SmoothTensor ASDAdjoint.AdjointModel (jet k) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
  have hj' (k : ℕ) : SmoothTensor ASDAdjoint.AdjointModel (jet' k) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T' hT' k
  have h1 : ∀ ⦃q⦄, q ∈ U → jet 1 q = jet' 1 q :=
    first_tensor_eq_on E J g D.val (jet 0) (jet' 0) (hj 0) (hj' 0) U hU hEq
  have h2 : ∀ ⦃q⦄, q ∈ U → jet 2 q = jet' 2 q :=
    first_tensor_eq_on E J g D.val (jet 1) (jet' 1) (hj 1) (hj' 1) U hU h1
  intro q hq
  have hJ (w : Fin 2 → TangentSpace (𝓡 4) q) :
      jetAt ASDAdjoint.AdjointModel g D.val T 2 q w =
        jetAt ASDAdjoint.AdjointModel g D.val T' 2 q w := by
    have hval := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT 2 q) w
    have hval' := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T' hT' 2 q) w
    exact hval.symm.trans ((congrArg (fun m => m w) (h2 hq)).trans hval')
  simp only [scalarNativeDeltaCore, hJ]

private theorem test_enclosed {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi (1 : ℝ)) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ tsupport ψ ⊆ Ioo a b := by
  by_cases hn : (tsupport ψ).Nonempty
  · obtain ⟨l, hl, hmin⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨r, hr, hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
    have h1 : (1 : ℝ) < l := hs hl
    have hlr : l ≤ r := hmin hr
    refine ⟨(1 + l) / 2, r + 1, by linarith, by linarith, ?_⟩
    intro t ht
    have hlt : l ≤ t := hmin ht
    have htr : t ≤ r := hmax ht
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hn
    refine ⟨2, 3, by norm_num, by norm_num, ?_⟩
    rw [hn]
    exact empty_subset _
private theorem smoothTensor_scale
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : P → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace A V)] [FiberBundle A V] [VectorBundle ℝ A V]
    [ContMDiffVectorBundle ∞ A V (𝓡 4)] {p : ℕ}
    (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
    (F : CovariantSobolev.Tensor (n := 4) (V := V) p)
    (hF : CovariantSobolev.SmoothTensor A F) :
    CovariantSobolev.SmoothTensor A (fun q => a q • F q) := by
  intro q k
  let chart := extChartAt (𝓡 4) q
  let e := trivializationAt A V q
  have haChart : ContDiffOn ℝ ∞ (fun x => a (chart.symm x)) chart.target := by
    exact (ha.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q)).contDiffOn
  refine ((haChart.mono Set.inter_subset_left).smul (hF q k)).congr ?_
  intro x hx
  let y := chart.symm x
  have hy : y ∈ e.baseSet := hx.2
  let L := e.continuousLinearEquivAt ℝ y hy
  change (e ⟨y, (a y • F y) (fun j => chartFrame q x (k j))⟩).2 =
    a y • (e ⟨y, F y (fun j => chartFrame q x (k j))⟩).2
  rw [smul_apply]
  change L (a y • F y (fun j => chartFrame q x (k j))) =
    a y • L (F y (fun j => chartFrame q x (k j)))
  exact map_smul L _ _





private theorem locally_zero_test {a b : ℝ} {ψ : ℝ → ℝ}
    (h : tsupport ψ ⊆ Ioo a b) (t : ℝ) (ht : t ∉ Ioo a b) :
    ψ t = 0 ∧ deriv ψ t = 0 ∧ deriv (deriv ψ) t = 0 := by
  have h0 : t ∉ tsupport ψ := fun hq => ht (h hq)
  have h1 : t ∉ tsupport (deriv ψ) := fun hq => h0 (tsupport_deriv_subset hq)
  have h2 : t ∉ tsupport (deriv (deriv ψ)) := fun hq => h1 (tsupport_deriv_subset hq)
  exact ⟨image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport h2⟩

private theorem combination_zero_Lp {X C : Type*} [MeasurableSpace X]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (μ : Measure X)
    (w x₀ x₁ x₂ : Lp C 2 μ) (a b : ℝ) (W F₀ F₁ F₂ : X → C)
    (hW : (fun q => w q) =ᵐ[μ] W) (h₀ : (fun q => x₀ q) =ᵐ[μ] F₀)
    (h₁ : (fun q => x₁ q) =ᵐ[μ] F₁) (h₂ : (fun q => x₂ q) =ᵐ[μ] F₂)
    (h : ∀ᵐ q ∂μ, W q - F₂ q + a • F₁ q - b • F₀ q = 0) :
    w - x₂ + a • x₁ - b • x₀ = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (w - x₂ + a • x₁) (b • x₀),
    Lp.coeFn_add (w - x₂) (a • x₁), Lp.coeFn_sub w x₂, Lp.coeFn_smul a x₁,
    Lp.coeFn_smul b x₀, Lp.coeFn_zero C 2 μ, hW, h₀, h₁, h₂, h]
    with q hs ha hd ha₁ hb₀ hz hw hq₀ hq₁ hq₂ hq
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hs ha hd ha₁ hb₀ hz
  rw [hs, ha, hd, ha₁, hb₀, hz, hw, hq₀, hq₁, hq₂]
  exact hq

private theorem compact_test_product {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {f : ℝ → ℂ} (hf : MemLp f 2 μ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hC : HasCompactSupport ψ) :
    Integrable (fun t => f t * (ψ t : ℂ)) μ := by
  have hψC : Continuous (fun t => (ψ t : ℂ)) := Complex.continuous_ofReal.comp hψ
  have hz : HasCompactSupport (fun t => (ψ t : ℂ)) := by
    apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro t ht
    apply subset_closure
    intro h
    exact ht (by simp [h])
  have hm : MemLp (fun t => (ψ t : ℂ)) 2 μ := hψC.memLp_of_hasCompactSupport hz
  exact hf.integrable_mul hm

private theorem weak_mode_from_profile
    (f₀ f₁ f₂ : ℝ → ℂ) (a c : ℂ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hC : HasCompactSupport ψ)
    (hf₀ : MemLp f₀ 2 (volume : Measure ℝ)) (hf₁ : MemLp f₁ 2 (volume : Measure ℝ))
    (hf₂ : MemLp f₂ 2 (volume : Measure ℝ))
    (hFirst : (∫ t, f₁ t * (ψ t : ℂ)) = -(∫ t, f₀ t * ((deriv ψ t : ℝ) : ℂ)))
    (hSecond : (∫ t, f₂ t * (ψ t : ℂ)) = ∫ t, f₀ t * ((deriv (deriv ψ) t : ℝ) : ℂ))
    (hPoint : ∀ᵐ t ∂(volume : Measure ℝ),
      (a * f₀ t - f₂ t + c * f₁ t) * (ψ t : ℂ) = 0) :
    (∫ t, f₀ t * (a * (ψ t : ℂ) - ((deriv (deriv ψ) t : ℝ) : ℂ) -
      c * ((deriv ψ t : ℝ) : ℂ))) = 0 := by
  have hC₂ : ContDiff ℝ (1 + 1) ψ := by convert hψ using 1; norm_num
  have hdψ := (contDiff_succ_iff_deriv.mp hC₂).2.2
  have h0 := compact_test_product hf₀ hψ.continuous hC
  have h1 := compact_test_product hf₁ hψ.continuous hC
  have h2 := compact_test_product hf₂ hψ.continuous hC
  have hd := compact_test_product hf₀ hdψ.continuous hC.deriv
  have hdd := compact_test_product hf₀ (hdψ.continuous_deriv le_rfl) hC.deriv.deriv
  let A := fun t => a * (f₀ t * (ψ t : ℂ))
  let C₁ := fun t => c * (f₁ t * (ψ t : ℂ))
  let C₂ := fun t => f₂ t * (ψ t : ℂ)
  let D := fun t => c * (f₀ t * ((deriv ψ t : ℝ) : ℂ))
  let D₂ := fun t => f₀ t * ((deriv (deriv ψ) t : ℝ) : ℂ)
  have hA : Integrable A (volume : Measure ℝ) := h0.const_mul a
  have hC₁ : Integrable C₁ (volume : Measure ℝ) := h1.const_mul c
  have hC₂ : Integrable C₂ (volume : Measure ℝ) := h2
  have hD : Integrable D (volume : Measure ℝ) := hd.const_mul c
  have hD₂ : Integrable D₂ (volume : Measure ℝ) := hdd
  have hP : (∫ t, (A - C₂ + C₁) t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hPoint] with t ht
    change a * (f₀ t * (ψ t : ℂ)) - f₂ t * (ψ t : ℂ) + c * (f₁ t * (ψ t : ℂ)) = 0
    linear_combination ht
  have hP' : (∫ t, A t) - (∫ t, C₂ t) + (∫ t, C₁ t) = 0 := by
    calc
      _ = (∫ t, (A - C₂) t) + (∫ t, C₁ t) :=
        congrArg (fun z : ℂ => z + ∫ t, C₁ t) (integral_sub hA hC₂).symm
      _ = ∫ t, (A - C₂ + C₁) t := (integral_add (hA.sub hC₂) hC₁).symm
      _ = 0 := hP
  simp only [A, C₁, C₂, integral_const_mul, hFirst, hSecond, mul_neg] at hP'
  have hEq : (∫ t, f₀ t * (a * (ψ t : ℂ) -
      ((deriv (deriv ψ) t : ℝ) : ℂ) - c * ((deriv ψ t : ℝ) : ℂ))) =
      ∫ t, (A - D₂ - D) t := by
    apply integral_congr_ae
    filter_upwards with t
    change _ = a * (f₀ t * (ψ t : ℂ)) - f₀ t * ((deriv (deriv ψ) t : ℝ) : ℂ) -
      c * (f₀ t * ((deriv ψ t : ℝ) : ℂ))
    ring
  calc
    _ = ∫ t, (A - D₂ - D) t := hEq
    _ = (∫ t, (A - D₂) t) - (∫ t, D t) := integral_sub (hA.sub hD₂) hD
    _ = (∫ t, A t) - (∫ t, D₂ t) - (∫ t, D t) :=
      congrArg (fun z : ℂ => z - ∫ t, D t) (integral_sub hA hD₂)
    _ = 0 := by simpa only [A, D₂, D, integral_const_mul, sub_eq_add_neg] using hP'

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_original_reference_harmonic_field_satisfies_every_reciprocal_end_mode :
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μb := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μb;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μb] fun y => FixedCone.zeroFormInclusion (f y)) →
    S.BoundaryIsFlat →
    let dt := (volume : Measure ℝ);
    let read := fun (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
      (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
    let Opp := -κ e;
    let I := Set.Ioi (1 : ℝ);
    let mt := dt.restrict I;
    let V := lp (fun _ : ℕ => ℂ) 2;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let Test := fun ψ : ℝ → ℝ => ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
    ∀ (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)),
      (∀ v, let ab := WithLp.ofLp (readScalar v);
        readScalar ((Complex.I : ℂ) • v) = WithLp.toLp 2 (-ab.2,ab.1)) →
    ∀ TB : V →ₗ.[ℂ] V,
      (∀ x y, (x,y) ∈ TB.graph ↔ let xx := WithLp.ofLp (readScalar x);
        let yy := WithLp.ofLp (readScalar y);
        (∃ z : EndH, (ι xx.1,z) ∈ H.graph ∧ (z,ι yy.1) ∈ H.graph) ∧
        (∃ z : EndH, (ι xx.2,z) ∈ H.graph ∧ (z,ι yy.2) ∈ H.graph)) →
      (∀ x y, (x,y) ∈ TB.graph ↔ ∀ j : ℕ,
        b.repr y j = ((freq j : ℂ)^2) * b.repr x j) →
    ∀ (v : Tensor), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
      (∀ᵐ q : P ∂μ, Δ v q 0 = 0) →
    ∀ (cylRead : B × ↥I ≃ₜ (U : Set P)),
      (∀ (x : B × ↥I), (((cylRead x).val : P).val : Completion.Ambient disk) =
        ASDGeometry.openEndMap (d := disk) e
          (x.1.val, ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩)) →
      (Measure.map (fun z : B × ↥I => (cylRead z).val)
        (μb.prod (dt.comap (Subtype.val : ↥I → ℝ))) = μ.restrict U) →
      let q := fun (x : B) (t : ↥I) => (cylRead (x,t)).val;
      let uPhys := fun (x : B) (t : ↥I) => read (q x t) (φ (q x t) • v (q x t) 0);
      (∀ a b : ℝ, 1 < a → a ≤ b →
        ∃ (A Bnd : ℝ) (core : Core), 1 < A ∧ A ≤ a ∧ b ≤ Bnd ∧
          (∀ (x : B) (t : ↥I), t.val ∉ Set.Icc A Bnd → core.val.val (q x t) 0 = 0) ∧
          ∀ (x : B) (t : ↥I), t.val ∈ Set.Ioo a b →
            core.val.val (q x t) 0 = φ (q x t) • v (q x t) 0) →
      ∀ u : Lp V 2 mt,
        (∀ᵐ t : ↥I ∂(dt.comap (Subtype.val : ↥I → ℝ)), ∀ᵐ x : B ∂μb,
          let xy := WithLp.ofLp (readScalar (u t.val));
          xy.1 x = uPhys x t ∧ xy.2 x = 0) →
        ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
          (∫ t : ℝ, b.repr (u t) j *
            (((freq j : ℂ)^2 - (Opp : ℂ)^2) * (ψ t : ℂ) -
             ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (Opp : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂mt) = 0 := by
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ Core hGeom hReg e U hU hRegion hν z₀
    Kb B μb EndR EndH A hA hreg cov hcov d div H ι hι hFlat dt read Opp I mt V Tensor Test
    b freq readScalar hRot TB hPhysical hDiag v hv hHarm cylRead hCyl hMeasure q uPhys
    hCore u hu j ψ hψ
  obtain ⟨lo, hi, hlo, hlt, hSupp⟩ := test_enclosed hψ.2.1 hψ.2.2
  obtain ⟨l, r, core, hl, hllo, hhir, hOutside, hInside⟩ := hCore lo hi hlo hlt.le
  have hlr : l ≤ r := hllo.trans (hlt.le.trans hhir)
  obtain ⟨hp, hProfiles⟩ :=
    OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs.the_same_compact_end_core_has_its_joint_angular_and_time_test
      S hGeom hReg e U hU hRegion hν z₀ ι hι hFlat
  let time (t : ↥I) : Completion.PositiveTime := ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) (show (1 : ℝ) < t.val from t.property)⟩
  have hPoint (x : B) (t : ↥I) :
      ASDGeometry.endPoint G e (x.val, time t) (hp x (time t)) = q x t := by
    apply Subtype.ext
    exact (hCyl (x,t)).symm
  have hCut (x : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val)
      (hOut : tm.val ∉ Icc l r) :
      core.val.val (ASDGeometry.endPoint G e (x.val, tm) (hp x tm)) 0 = 0 := by
    let t : ↥I := ⟨tm.val, ht⟩
    have htEq : time t = tm := Subtype.ext rfl
    have hP := hPoint x t
    simp only [htEq] at hP
    rw [hP]
    exact hOutside x t hOut
  obtain ⟨M, f, fww, hM, hMeas, hWMeas, hD, hCont2, hBound, hWBound, hZero, hWM, hSlices,
    hAt⟩ := hProfiles core l r hl hlr hCut
  let T : Tensor := core.val.val
  have hT : SmoothTensor ASDAdjoint.AdjointModel T := core.val.property.1
  have hAtRead (x : B) (t : ↥I) :
      f 0 (x,t.val) = read (q x t) (T (q x t) 0) ∧
      read (q x t) (φ (q x t) • Δ (fun p : P => (φ p)⁻¹ • T p) (q x t) 0) =
        fww (x,t.val) - f 2 (x,t.val) + (2 * κ e) • f 1 (x,t.val) -
          (κ e)^2 • f 0 (x,t.val) := by
    obtain ⟨sl, hs⟩ := hAt (time t) t.property
    have h := hs x
    dsimp only at h
    rw [hPoint x t] at h
    exact ⟨h.2.2.1.trans h.1, h.2.2.2.2.2.2.2⟩
  run_tac liftM (recordBoundary "SAME_MEASURED_COMPACT_CORE")
  obtain ⟨_, hSmoothWeight, hPosWeight, _⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg
  let strip : Set U := (fun z : U => (cylRead.symm z).2.val) ⁻¹' Ioo lo hi
  let Ω : Set P := (Subtype.val : U → P) '' strip
  have hOpenStrip : IsOpen strip :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_snd.comp cylRead.symm.continuous))
  have hOpenΩ : IsOpen Ω := hU.isOpenMap_subtype_val strip hOpenStrip
  have hStrip (x : B) (t : ↥I) (ht : t.val ∈ Ioo lo hi) : q x t ∈ Ω := by
    refine ⟨cylRead (x,t), ?_, rfl⟩
    change (cylRead.symm (cylRead (x,t))).2.val ∈ Ioo lo hi
    rwa [cylRead.symm_apply_apply]
  let R : Tensor := fun p => (φ p)⁻¹ • T p
  have hR : SmoothTensor ASDAdjoint.AdjointModel R :=
    smoothTensor_scale (fun p => (φ p)⁻¹)
      (hSmoothWeight.inv₀ fun p => (hPosWeight p).1.ne') T hT
  have hEq : ∀ ⦃p : P⦄, p ∈ Ω → R p = v p := by
    intro p hpΩ
    obtain ⟨z, hz, rfl⟩ := hpΩ
    let x := cylRead.symm z
    have hx : cylRead x = z := cylRead.apply_symm_apply z
    have ht : x.2.val ∈ Ioo lo hi := hz
    have h := hInside x.1 x.2 ht
    change T (cylRead x).val 0 = φ (cylRead x).val • v (cylRead x).val 0 at h
    rw [hx] at h
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := funext fun i => Fin.elim0 i
    rw [hw]
    change (φ z.val)⁻¹ • T z.val 0 = v z.val 0
    rw [h, smul_smul, inv_mul_cancel₀ (hPosWeight z.val).1.ne', one_smul]
  have hDelta : ∀ ⦃p : P⦄, p ∈ Ω → Δ R p = Δ v p := native_delta_eq_on E J g Aref Dref R v hR hv Ω hOpenΩ hEq
  let timeVol := dt.comap (Subtype.val : ↥I → ℝ)
  letI : IsFiniteMeasure μb := patchedConeMeasure_isFinite Kb hν
  letI : SigmaFinite timeVol := SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]; infer_instance)
  have hPull : MeasurePreserving (fun p : B × ↥I => (cylRead p).val)
      (μb.prod timeVol) (μ.restrict U) :=
    ⟨(continuous_subtype_val.comp cylRead.continuous).measurable, hMeasure⟩
  have hPullAE : ∀ᵐ p : B × ↥I ∂(μb.prod timeVol), Δ v (q p.1 p.2) 0 = 0 :=
    hPull.quasiMeasurePreserving.tendsto_ae (ae_restrict_of_ae hHarm)
  have hSwap := Measure.measurePreserving_swap (μ := timeVol) (ν := μb)
  have hTimeHarm : ∀ᵐ t : ↥I ∂timeVol, ∀ᵐ x : B ∂μb, Δ v (q x t) 0 = 0 :=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.tendsto_ae hPullAE)
  run_tac liftM (recordBoundary "SAME_RECIPROCAL_GERM")
  let fzero : Fin 3 → B × ℝ → C := fun _ _ => 0
  obtain ⟨zTime, z, hZ0, hZ1, hZ, _, hIBP, _⟩ :=
    OriginalASDPhysicalColorPairsGiveTimeTestsInTheSameSpectralHilbertSpace.the_same_physical_color_pair_time_tests_are_in_the_actual_spectral_Hilbert_space
      K e (ν : ℝ) hν readScalar hRot l r M hl hlr hM f fzero
      (fun i => ⟨hMeas i, stronglyMeasurable_const⟩)
      (fun i x t => ⟨hD i x t, hasDerivAt_const t 0⟩)
      (fun x => ⟨hCont2 x, continuous_const⟩)
      (fun i x t => ⟨hBound i x t, by simpa only [fzero, norm_zero] using hM⟩)
      (fun x t ht => ⟨(hZero x t ht).1 0, rfl⟩)
  choose z₀s w mid hz₀s hw hFirst hSecond using hSlices
  let wTime : ℝ → V := fun t => readScalar.symm (WithLp.toLp 2 (w t, 0))
  have hWRead (t : ℝ) : readScalar (wTime t) = WithLp.toLp 2 (w t, 0) :=
    readScalar.apply_symm_apply _
  have hSecondColor (i : Fin 3) (t : ℝ) : (readScalar (zTime i t)).snd = 0 := by
    apply Lp.ext
    exact (hZ1 i t).trans (Lp.coeFn_zero _ _ _).symm
  have hFirstColor (t : ℝ) : (readScalar (zTime 0 t)).fst = z₀s t :=
    Lp.ext ((hZ0 0 t).trans (hz₀s t).symm)
  have hGraph (t : ℝ) : (zTime 0 t, wTime t) ∈ TB.graph := by
    apply (hPhysical _ _).mpr
    change (∃ m : EndH, (ι (readScalar (zTime 0 t)).fst,m) ∈ H.graph ∧
        (m,ι (readScalar (wTime t)).fst) ∈ H.graph) ∧
      (∃ m : EndH, (ι (readScalar (zTime 0 t)).snd,m) ∈ H.graph ∧
        (m,ι (readScalar (wTime t)).snd) ∈ H.graph)
    rw [hWRead, hFirstColor, hSecondColor]
    refine ⟨⟨mid t, hFirst t, hSecond t⟩, ⟨0, ?_, ?_⟩⟩
    · rw [map_zero]
      exact H.graph.zero_mem
    · change ((0 : EndH), ι (0 : EndR)) ∈ H.graph
      rw [map_zero]
      exact H.graph.zero_mem
  have hBoth : ∀ᵐ t : ℝ ∂mt, t ∈ Ioo lo hi →
      u t = zTime 0 t ∧
      wTime t - zTime 2 t + (2 * κ e) • zTime 1 t - (κ e)^2 • zTime 0 t = 0 := by
    apply (ae_restrict_iff_subtype measurableSet_Ioi).2
    filter_upwards [hu, hTimeHarm] with t hUread hHtime
    intro ht
    have hU0 : (readScalar (u t.val)).fst = (readScalar (zTime 0 t.val)).fst := by
      apply Lp.ext
      filter_upwards [hUread, hZ0 0 t.val] with x hx hz
      have hr0 : f 0 (x,t.val) = uPhys x t :=
        (hAtRead x t).1.trans (congrArg (read (q x t)) (hInside x t ht))
      exact hx.1.trans (hr0.symm.trans hz.symm)
    have hU1 : (readScalar (u t.val)).snd = (readScalar (zTime 0 t.val)).snd := by
      apply Lp.ext
      filter_upwards [hUread, hZ1 0 t.val] with x hx hz
      exact hx.2.trans hz.symm
    have hUEq : u t.val = zTime 0 t.val :=
      readScalar.injective (WithLp.ofLp_injective 2 (Prod.ext hU0 hU1))
    refine ⟨hUEq, ?_⟩
    have hColor : ∀ᵐ x : B ∂μb,
        fww (x,t.val) - f 2 (x,t.val) + (2 * κ e) • f 1 (x,t.val) -
          (κ e)^2 • f 0 (x,t.val) = 0 := by
      filter_upwards [hHtime] with x hx
      have hg := hDelta (hStrip x t ht)
      have hLocal := (hAtRead x t).2
      change read (q x t) (φ (q x t) • Δ R (q x t) 0) = _ at hLocal
      rw [hg, hx, smul_zero] at hLocal
      have hz : read (q x t) 0 = 0 := by
        change idColor (originalActualAdjointEndCoefficient E e (q x t) 0) = 0
        rw [← original_actual_adjoint_end_coefficient_linear_full_value E e (q x t) 0,
          map_zero, map_zero]
      exact hLocal.symm.trans hz
    have hSum := combination_zero_Lp μb (w t.val) (readScalar (zTime 0 t.val)).fst
      (readScalar (zTime 1 t.val)).fst (readScalar (zTime 2 t.val)).fst
      (2 * κ e) ((κ e)^2) (fun x => fww (x,t.val)) (fun x => f 0 (x,t.val))
      (fun x => f 1 (x,t.val)) (fun x => f 2 (x,t.val))
      (hw t.val) (hZ0 0 t.val) (hZ0 1 t.val) (hZ0 2 t.val) hColor
    apply readScalar.injective
    rw [map_zero, map_sub, map_add, map_sub, map_smul, map_smul, hWRead]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact hSum
    · change (0 : EndR) - (readScalar (zTime 2 t.val)).snd +
        (2 * κ e) • (readScalar (zTime 1 t.val)).snd -
        (κ e)^2 • (readScalar (zTime 0 t.val)).snd = 0
      rw [hSecondColor, hSecondColor, hSecondColor]
      simp only [sub_zero, smul_zero, add_zero]
  let c := fun (i : Fin 3) (t : ℝ) => b.repr (z i t) j
  have hCoeffMem (i : Fin 3) : MemLp (c i) 2 dt :=
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp (z i)
  have hZae : ∀ᵐ t : ℝ ∂dt, ∀ i : Fin 3, z i t = zTime i t :=
    ae_all_iff.mpr (fun i => (hZ i).2.2.1)
  have hZae' := ae_restrict_of_ae (s := I) hZae
  let α : ℂ := (freq j : ℂ)^2 - (Opp : ℂ)^2
  let k : ℂ := (2 * κ e : ℝ)
  have hDrift : (2 * (Opp : ℂ)) = -k := by simp [Opp, k]
  have hPower : ((κ e ^ 2 : ℝ) : ℂ) = (Opp : ℂ)^2 := by simp [Opp]
  have hOnSlab : ∀ᵐ t ∂mt, t ∈ Ioo lo hi →
      b.repr (u t) j = c 0 t ∧ α * c 0 t - c 2 t + k * c 1 t = 0 := by
    filter_upwards [hBoth, hZae'] with t ht hz
    intro hti
    obtain ⟨hUeq, hSum⟩ := ht hti
    refine ⟨?_, ?_⟩
    · change b.repr (u t) j = b.repr (z 0 t) j
      rw [hUeq, hz 0]
    have hSum' : wTime t - zTime 2 t + k • zTime 1 t -
        (((κ e)^2 : ℝ) : ℂ) • zTime 0 t = 0 := hSum
    have hc := congrArg (fun y : V => b.repr y j) hSum'
    simp only [map_sub, map_add, map_smul, map_zero, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, lp.coeFn_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hc
    rw [(hDiag _ _).mp (hGraph t) j, hPower] at hc
    dsimp only [α, c]
    rw [hz 0, hz 1, hz 2]
    linear_combination hc
  have hCψ : ContDiff ℝ (1 + 1) ψ := by convert hψ.1 using 1; norm_num
  have hDψ := (contDiff_succ_iff_deriv.mp hCψ).2.2
  have hIBP₁ : (∫ t, c 1 t * (ψ t : ℂ)) =
      -(∫ t, c 0 t * ((deriv ψ t : ℝ) : ℂ)) :=
    hIBP b 0 j ψ (hψ.1.of_le (by norm_num)) hψ.2.1
  have hIBP₂ : (∫ t, c 2 t * (ψ t : ℂ)) =
      ∫ t, c 0 t * ((deriv (deriv ψ) t : ℝ) : ℂ) := by
    have hh : (∫ t, c 2 t * (ψ t : ℂ)) =
        -(∫ t, c 1 t * ((deriv ψ t : ℝ) : ℂ)) :=
      hIBP b 1 j ψ (hψ.1.of_le (by norm_num)) hψ.2.1
    rw [hh, show (∫ t, c 1 t * ((deriv ψ t : ℝ) : ℂ)) =
      -(∫ t, c 0 t * ((deriv (deriv ψ) t : ℝ) : ℂ)) from
      hIBP b 0 j (deriv ψ) hDψ hψ.2.1.deriv, neg_neg]
  have hPointwise : ∀ᵐ t ∂dt, (α * c 0 t - c 2 t + k * c 1 t) * (ψ t : ℂ) = 0 := by
    have hh := (ae_restrict_iff' measurableSet_Ioi).mp hOnSlab
    filter_upwards [hh] with t ht
    by_cases hti : t ∈ Ioo lo hi
    · have hI : t ∈ I := hlo.trans hti.1
      rw [(ht hI hti).2, zero_mul]
    · rw [(locally_zero_test hSupp t hti).1, Complex.ofReal_zero, mul_zero]
  have hGlobal := weak_mode_from_profile (c 0) (c 1) (c 2) α k ψ hψ.1 hψ.2.1
    (hCoeffMem 0) (hCoeffMem 1) (hCoeffMem 2) hIBP₁ hIBP₂ hPointwise
  calc
    _ = ∫ t, c 0 t * (α * (ψ t : ℂ) - ((deriv (deriv ψ) t : ℝ) : ℂ) -
        k * ((deriv ψ t : ℝ) : ℂ)) ∂mt := by
      apply integral_congr_ae
      filter_upwards [hOnSlab] with t ht
      rw [hDrift, neg_mul, ← sub_eq_add_neg]
      by_cases hti : t ∈ Ioo lo hi
      · rw [(ht hti).1]
      · obtain ⟨h0,h1,h2⟩ := locally_zero_test hSupp t hti
        simp [h0, h1, h2]
    _ = 0 := by
      change (∫ t in I, _) = 0
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hGlobal
      · intro t ht
        have hti : t ∉ Ioo lo hi := fun hh => ht (hlo.trans hh.1)
        obtain ⟨h0,h1,h2⟩ := locally_zero_test hSupp t hti
        simp [h0, h1, h2]

run_cmd recordBoundary "ACTUAL_RECIPROCAL_WEAK_MODE"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceReciprocalHarmonicFieldsEnterTheActualEndWeakModes
