import KnotHolonomy.ProofExecution20261113.OriginalASDTimeTranslationPreservesTheSameMeasuredEndAndWeightRatio
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndPlateauLocalization

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1320:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_259d263e6717_B1320_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
private theorem exact_zero_read :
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
  let Adj := ASDAdjoint.Fiber S.bundle;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let I := AdjointModelIdentification.modelIdentification.val;
  let Z := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 0;
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
  ∀ e : Bool, ∃ Read : P → Z →L[ℝ] SU2HilbertTrace.HilbertSU2,
    (∀ q : P, (originalActualAdjointEndCoefficientLinear S.bundle e q).IsInvertible →
      Function.Injective (Read q)) ∧
    ∀ (q : P) (a : Tensor),
      Read q (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad
        S.metricData.metric q b (a q)) =
        I (originalActualAdjointEndCoefficient S.bundle e q (a q 0)) := by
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
  intro Adj ad b I Z Tensor e
  let r := ASDDomains.coefficientDimension
  let H := EuclideanSpace ℝ (Fin r)
  let idx := fun (i : Fin r) =>
    ((Fin.elim0 : Fin 0 → Fin 4), i)
  let reindex : Z ≃ₗ[ℝ] H :=
    { toFun := fun z => WithLp.toLp 2 (fun i => z (idx i))
      invFun := fun h => WithLp.toLp 2 (fun i => h i.2)
      left_inv := by
        intro z
        apply PiLp.ext
        intro i
        apply congrArg (fun k => z (k,i.2))
        funext j
        exact Fin.elim0 j
      right_inv := by
        intro h
        rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  let F (q : P) := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
  have hSurj (q : P) : Function.Surjective (F q) := by
    have hdim : Module.finrank ℝ (Adj q) = Module.finrank ℝ H := by
      calc
        Module.finrank ℝ (Adj q) = Module.finrank ℝ ad :=
          (VectorBundle.continuousLinearEquivAt ℝ ad Adj q).toLinearEquiv.finrank_eq
        _ = Module.finrank ℝ H := by simp [H,r,ad]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (F q).injective
  let B (q : P) := LinearIsometryEquiv.ofSurjective (F q) (hSurj q)
  let re := reindex.toContinuousLinearEquiv
  let Read (q : P) : Z →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    I.toLinearIsometry.toContinuousLinearMap.comp
      ((originalActualAdjointEndCoefficientLinear S.bundle e q).comp
        ((B q).symm.toLinearIsometry.toContinuousLinearMap.comp re.toContinuousLinearMap))
  refine ⟨Read,?_,?_⟩
  · intro q hq
    exact I.injective.comp (hq.injective.comp ((B q).symm.injective.comp re.injective))
  · intro q a
    have hRead :
        re (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
          ad S.metricData.metric q b (a q)) = F q (a q 0) := by
      apply PiLp.ext
      intro i
      change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad S.metricData.metric q b (a q) (idx i) = F q (a q 0) i
      rw [CFCMetricReadout.originalTensorReadout_full_value]
      have he : (fun j : Fin 0 => CovariantSobolev.metricFrame S.metricData.metric q ((idx i).1 j)) =
          0 := Subsingleton.elim _ _
      change CovariantSobolev.metricFiberCoefficient ad b q
        (a q (fun j : Fin 0 => CovariantSobolev.metricFrame S.metricData.metric q ((idx i).1 j))) i =
          F q (a q 0) i
      rw [he]
      have hz := congrArg (fun v : H => v i)
        (congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := 4) (V := Adj) ad q b) (a q 0))
      exact hz.symm
    change I (originalActualAdjointEndCoefficientLinear S.bundle e q ((B q).symm (re _))) = _
    rw [hRead]
    change I (originalActualAdjointEndCoefficientLinear S.bundle e q ((B q).symm (B q (a q 0)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply,original_actual_adjoint_end_coefficient_linear_full_value]

run_cmd recordBoundary "ORIGINAL_INJECTIVE_RANK_ZERO_PHYSICAL_READ"

set_option linter.unusedVariables false in
set_option linter.unusedVariables false in
set_option linter.unusedVariables false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
private theorem actual_smooth_pullback_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    let P := ASDGeometry.Complement S.completion;
    ∀ (side : Bool) (region : Set P), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ region, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) →
      ∀ (T Tχ : ASDAdjoint.CovariantTensor S.bundle 0)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hTχ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tχ),
      ∀ q ∈ region,
        (∀ᶠ y in 𝓝 q, Tχ y = originalActualAdjointTensorPullback S.bundle S.adjoint side f T y) →
        originalActualAdjointEndCoefficient S.bundle side q (Tχ q 0) =
          originalActualAdjointEndCoefficient S.bundle side (f q) (T (f q) 0) ∧
        ∀ (k : ℕ) (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q),
          originalActualAdjointEndCoefficient S.bundle side q
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint Tχ hTχ k q v) =
          originalActualAdjointEndCoefficient S.bundle side (f q)
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T hT k (f q)
              (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side region hregion hread a ha f hsource hf hfi hmetric hforward T Tχ hT hTχ q hq hnear
  have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q, _ :=
    fun x hx v w => hmetric x (hsource ▸ hx) v w
  have hGerm := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
    S.bundle S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint S.metricData.metric
    side region hregion hread a ha f hsource hf hfi hMetric' hforward Tχ T hTχ hT q hq hnear
  have hiq : (originalActualAdjointEndCoefficientLinear S.bundle side q).IsInvertible := by
    obtain ⟨z,hz,_,rfl⟩ := (hread q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle side z hz
  constructor
  · have h0 := original_actual_tensor_pullback_coefficient_at_vectors S.bundle S.adjoint side f
      Tχ T q hiq (Filter.Eventually.self_of_nhds (x := q) hnear) 0 0
      (fun i => Fin.elim0 i)
    exact h0.symm
  · intro k v
    exact (original_actual_tensor_pullback_coefficient_at_vectors
      S.bundle S.adjoint side f
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint Tχ hTχ k)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT k) q hiq
      (Filter.Eventually.self_of_nhds (x := q) (hGerm k))
      v (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) (fun _ => rfl)).symm

run_cmd recordBoundary "LITERAL_SMOOTH_TRANSPORT_OF_ALL_NATIVE_JETS"

open scoped InnerProductSpace

private def restrictLp {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure M) (D : Set M) :
    Lp V 2 μ →L[ℝ] Lp V 2 (μ.restrict D) :=
  Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ))

private theorem restrictLp_read {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure M} (D : Set M) (x : Lp V 2 μ) :
    (fun q => restrictLp μ D x q) =ᵐ[μ.restrict D] fun q => x q :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)) x

private def restrictLpOfLe {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure M} (h : ν ≤ μ) : Lp F 2 μ →L[ℝ] Lp F 2 ν :=
  Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := ν) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using h)

private theorem restrictLpOfLe_read {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure M} (h : ν ≤ μ) (x : Lp F 2 μ) :
    (fun q => restrictLpOfLe h x q) =ᵐ[ν] fun q => x q :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := ν) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using h) x

private theorem local_measure_restrict {W V : Set (Model 4)}
    (ρ : Model 4 → ℝ) (hV : MeasurableSet V) (hVW : V ⊆ W) :
    (LocalWeightedMatrixIBP.localWeightedVolume W ρ).restrict V =
      LocalWeightedMatrixIBP.localWeightedVolume V ρ := by
  unfold LocalWeightedMatrixIBP.localWeightedVolume
  rw [restrict_withDensity hV,Measure.restrict_restrict_of_subset hVW]

private theorem test_integral_restrict {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ : Measure (Model 4))
    (V : Set (Model 4)) (h ψ : Model 4 → F) (hψ : tsupport ψ ⊆ V) :
    (∫ z, inner ℝ (h z) (ψ z) ∂(μ.restrict V)) =
      ∫ z, inner ℝ (h z) (ψ z) ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have h0 := image_eq_zero_of_notMem_tsupport (f := ψ) (fun hs => hz (hψ hs))
  rw [h0,inner_zero_right]

private theorem inner_lp_read {M F : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure M}
    (x : Lp F 2 μ) (ψ : M → F) (hψ : MemLp ψ 2 μ) :
    inner ℝ x (hψ.toLp ψ) = ∫ z, inner ℝ (x z) (ψ z) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hψ] with z hz
  rw [hz]

private theorem lp_dist_of_ae_diff_norm {M N F H : Type*}
    [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure M} {ν : Measure N} {g : M → N} (hg : MeasurePreserving g μ ν)
    (v w : Lp F 2 ν) (a b : Lp H 2 μ)
    (h : ∀ᵐ q ∂μ, ‖v (g q) - w (g q)‖ = ‖a q - b q‖) :
    dist v w = dist a b := by
  rw [dist_eq_norm, dist_eq_norm,Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  let R : N → F := fun z => (v - w) z
  change eLpNorm R 2 ν = _
  have hmap : (Measure.map g μ) = ν := hg.map_eq
  have hv : AEStronglyMeasurable R (Measure.map g μ) :=
    hmap.symm ▸ (Lp.aestronglyMeasurable (v - w))
  have he : eLpNorm R 2 ν = eLpNorm (R ∘ g) 2 μ :=
    hmap ▸ (eLpNorm_map_measure hv hg.measurable.aemeasurable)
  rw [he]
  apply eLpNorm_congr_norm_ae (hv.comp_aemeasurable hg.measurable.aemeasurable)
    (Lp.aestronglyMeasurable (a-b))
  filter_upwards [h,hg.quasiMeasurePreserving.ae (Lp.coeFn_sub v w),Lp.coeFn_sub a b]
    with q hq hqDiff hqPhys
  exact (congrArg norm hqDiff).trans (hq.trans (congrArg norm hqPhys.symm))

private theorem lp_ae_pair_limit {M N F H : Type*}
    [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure M} {ν : Measure N} {g : M → N} (hg : MeasurePreserving g μ ν)
    {w : ℕ → Lp F 2 ν} {a : ℕ → Lp H 2 μ} {wLim : Lp F 2 ν} {aLim : Lp H 2 μ}
    (hw : Tendsto w atTop (𝓝 wLim)) (ha : Tendsto a atTop (𝓝 aLim)) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ᵐ q ∂μ,
      Tendsto (fun n => w (seq n) (g q)) atTop (𝓝 (wLim (g q))) ∧
      Tendsto (fun n => a (seq n) q) atTop (𝓝 (aLim q)) := by
  obtain ⟨s,hs,hL⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  obtain ⟨t,ht,hR⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ha.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨s ∘ t,hs.comp ht,?_⟩
  filter_upwards [hg.quasiMeasurePreserving.ae hL,hR] with q hq hr
  exact ⟨hq.comp ht.tendsto_atTop,hr⟩

private theorem lp_ae_norm_limit {M N F H : Type*}
    [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure M} {ν : Measure N} {g : M → N} (hg : MeasurePreserving g μ ν)
    {w : ℕ → Lp F 2 ν} {a : ℕ → Lp H 2 μ} {wLim : Lp F 2 ν} {aLim : Lp H 2 μ}
    (hw : Tendsto w atTop (𝓝 wLim)) (ha : Tendsto a atTop (𝓝 aLim))
    (hn : ∀ n, ∀ᵐ q ∂μ, ‖w n (g q)‖ = ‖a n q‖) :
    ∀ᵐ q ∂μ, ‖wLim (g q)‖ = ‖aLim q‖ := by
  obtain ⟨s,_,hs⟩ := lp_ae_pair_limit hg hw ha
  filter_upwards [hs,ae_all_iff.2 hn] with q hq he
  exact tendsto_nhds_unique hq.1.norm
    (hq.2.norm.congr (fun n => (he (s n)).symm))

run_cmd recordBoundary "MEASURED_L2_SUBSEQUENCES_AND_RESTRICTED_GREEN_PAIRINGS"

private theorem memLp_via_chart_norm {M N F H : Type*}
    [MeasurableSpace M] [MeasurableSpace N] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure M} {ν : Measure N} {g : M → N} (hg : MeasurePreserving g μ ν)
    (f : N → F) (hf : AEStronglyMeasurable f ν) (b : Lp H 2 μ)
    (hn : ∀ᵐ q ∂μ, ‖f (g q)‖ = ‖b q‖) : MemLp f 2 ν := by
  have hm : AEStronglyMeasurable f (Measure.map g μ) := hg.map_eq.symm ▸ hf
  rw [← hg.map_eq,memLp_map_measure_iff hm hg.measurable.aemeasurable]
  exact (Lp.memLp b).congr_norm (hm.comp_aemeasurable hg.measurable.aemeasurable)
    (hn.mono fun q hq => hq.symm)

private theorem local_slot_limit {M N F H : Type*}
    [MeasurableSpace M] [MeasurableSpace N] [NormedAddCommGroup F] [CompleteSpace F]
    [NormedAddCommGroup H] {μ : Measure M} {ν : Measure N}
    {g : M → N} (hg : MeasurePreserving g μ ν)
    (v : ℕ → N → F) (hv : ∀ n, AEStronglyMeasurable (v n) ν)
    (w : ℕ → Lp H 2 μ) (wLim : Lp H 2 μ) (hw : Tendsto w atTop (𝓝 wLim))
    (hn : ∀ n, ∀ᵐ q ∂μ, ‖v n (g q)‖ = ‖w n q‖)
    (hd : ∀ n m, ∀ᵐ q ∂μ, ‖v n (g q) - v m (g q)‖ = ‖w n q - w m q‖) :
    ∃ (l : ℕ → Lp F 2 ν) (lLim : Lp F 2 ν),
      (∀ n, (fun z => l n z) =ᵐ[ν] v n) ∧
      Tendsto l atTop (𝓝 lLim) ∧
      (fun q => ‖lLim (g q)‖) =ᵐ[μ] (fun q => ‖wLim q‖) := by
  let hM (n : ℕ) := memLp_via_chart_norm hg (v n) (hv n) (w n) (hn n)
  let l (n : ℕ) := (hM n).toLp (v n)
  have hL (n : ℕ) : (fun z => l n z) =ᵐ[ν] v n := (hM n).coeFn_toLp
  have hD (n m : ℕ) : dist (l n) (l m) = dist (w n) (w m) := by
    apply lp_dist_of_ae_diff_norm hg
    filter_upwards [hg.quasiMeasurePreserving.ae (hL n),
      hg.quasiMeasurePreserving.ae (hL m),hd n m] with q hq hnq hDq
    simpa only [hq,hnq] using hDq
  have hc : CauchySeq l := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp hw.cauchySeq) ε hε
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [hD]
    exact hN n hn m hm
  obtain ⟨lLim,hlLim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l,lLim,hL,hlLim,?_⟩
  apply lp_ae_norm_limit hg hlLim hw
  intro n
  filter_upwards [hg.quasiMeasurePreserving.ae (hL n),hn n] with q hq h
  exact (congrArg norm hq).trans h

private theorem two_local_weak_slots_agree {α : Type*} [Fintype α]
    {V : Set (Model 4)} (hV : IsOpen V) (ρ : Model 4 → ℝ)
    (hρ : ContinuousOn ρ V)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (adj : (Model 4 → EuclideanSpace ℝ α) → (Model 4 → F))
    (l t : Lp (EuclideanSpace ℝ α) 2 (LocalWeightedMatrixIBP.localWeightedVolume V ρ))
    (l₀ t₀ : Lp F 2 (LocalWeightedMatrixIBP.localWeightedVolume V ρ))
    (hPrev : l₀ = t₀)
    (hL : ∀ (ψ : Model 4 → EuclideanSpace ℝ α), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
        (∫ z, inner ℝ (l z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume V ρ)) =
          ∫ z, inner ℝ (l₀ z) (adj ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume V ρ))
    (hT : ∀ (ψ : Model 4 → EuclideanSpace ℝ α), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
        (∫ z, inner ℝ (t z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume V ρ)) =
          ∫ z, inner ℝ (t₀ z) (adj ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume V ρ)) :
    l = t := by
  apply sub_eq_zero.mp
  apply LocalWeightedTestSeparation.lp_eq_zero_of_smooth_tests V ρ hV hρ
  intro ψ hψ hψK hψV
  have hmem := LocalWeightedLpTests.compact_test_memLp V ρ hV hρ ψ hψ hψK hψV
  rw [← inner_lp_read _ ψ hmem,inner_sub_left,inner_lp_read _ ψ hmem,
    inner_lp_read _ ψ hmem,hL ψ hψ hψK hψV,hT ψ hψ hψK hψV,hPrev,sub_self]

run_cmd recordBoundary "SMALLER_CHART_CAUCHY_COMPLETION_AND_WEIGHTED_TEST_UNIQUENESS"

set_option linter.style.haveILetI false in
private theorem smooth_jet_completion_in_one_chart
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    let G := S.completion; let P := ASDGeometry.Complement G
    let E := S.bundle; let J := S.adjoint
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric; let μ := S.measure
    let A := S.reference.val.val; let D := S.nativeAdjoint
    let r := ASDDomains.coefficientDimension
    let bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel :=
      stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    ∀ (q₀ : P) (V : Set (Model 4)), IsOpen V →
      V ⊆ AdjointTensorChartReadout.chartDomain E J q₀ →
    let e := extChartAt (𝓡 4) q₀
    let B := e.source ∩ e ⁻¹' V
    let μB := (μ : Measure P).restrict B
    let σ := LocalWeightedMatrixIBP.localWeightedVolume V (AdjointCoordinateDensity.density G g q₀)
    ∀ c : P → Model 4, MeasurePreserving c μB σ →
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor E 0)
      (hT : ∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n)),
    let Kslot (j : Fin 3) := EuclideanSpace ℝ (TensorHSReadout.Index 4 r
      (CovariantSobolev.tensorRank 0 j.val))
    let Pslot (j : Fin 3) := CovariantSobolev.JetValue (n := 4) (r := r) 0 j.val
    let F (j : Fin 3) (n : ℕ) := AdjointTensorChartReadout.localReadout E J g q₀ bF
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D (T n) (hT n) j.val)
    ∀ (w : ∀ j : Fin 3, ℕ → Lp (Pslot j) 2 μB)
      (wLim : ∀ j : Fin 3, Lp (Pslot j) 2 μB),
      (∀ j, Tendsto (w j) atTop (𝓝 (wLim j))) →
      (∀ j n, ∀ᵐ q ∂μB, ‖F j n (c q)‖ = ‖w j n q‖) →
      (∀ j n m, ∀ᵐ q ∂μB, ‖F j n (c q) - F j m (c q)‖ = ‖w j n q - w j m q‖) →
    ∃ (l : ∀ j : Fin 3, ℕ → Lp (Kslot j) 2 σ)
      (lLim : ∀ j : Fin 3, Lp (Kslot j) 2 σ),
      (∀ j n, (fun z => l j n z) =ᵐ[σ] F j n) ∧
      (∀ j, Tendsto (l j) atTop (𝓝 (lLim j))) ∧
      (∀ j, (fun q => ‖lLim j (c q)‖) =ᵐ[μB] (fun q => ‖wLim j q‖)) ∧
      ∀ (i : ℕ) (hi : i + 1 < 3)
        (ψ : Model 4 → Kslot ⟨i+1,hi⟩),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
        (∫ z, inner ℝ (lLim ⟨i+1,hi⟩ z) (ψ z) ∂σ) =
          ∫ z, inner ℝ (lLim ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩ z)
            ((AdjointTensorChartGreen.chartAdjoint E J g A D q₀ bF
              (CovariantSobolev.tensorRank 0 i) ψ) z) ∂σ := by
  classical
  intro G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro g μ A D r bF q₀ V hV hVW e B μB σ c hC T hT Kslot Pslot F w wLim hw hn hd
  let W := AdjointTensorChartReadout.chartDomain E J q₀
  let ρ := AdjointCoordinateDensity.density G g q₀
  let μW := LocalWeightedMatrixIBP.localWeightedVolume W ρ
  have hWV : μW.restrict V = σ := local_measure_restrict ρ hV.measurableSet hVW
  have hρ : ContinuousOn ρ V :=
    ((AdjointCoordinateDensity.density_contDiffOn g q₀).mono (fun z hz => (hVW hz).1)).continuousOn
  have hFS (j : Fin 3) (n : ℕ) : AEStronglyMeasurable (F j n) σ := by
    apply AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
    apply ContinuousOn.aestronglyMeasurable _ hV.measurableSet
    exact ((AdjointTensorChartReadout.localReadout_smooth E J g q₀ bF
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D (T n) (hT n) j.val)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D (T n) (hT n) j.val)).mono
      hVW).continuousOn
  choose l lLim hRead hLim hNorm using fun j =>
    local_slot_limit hC (F j) (hFS j) (w j) (wLim j) (hw j) (hn j) (hd j)
  refine ⟨l,lLim,hRead,hLim,hNorm,?_⟩
  intro i hi ψ hψ hψK hψV
  let j : Fin 3 := ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩
  let j' : Fin 3 := ⟨i+1,hi⟩
  let adj := AdjointTensorChartGreen.chartAdjoint E J g A D q₀ bF
    (CovariantSobolev.tensorRank 0 i) ψ
  have ha := AdjointTensorChartGreen.chartAdjoint_smooth_compact_support E J g A D
    q₀ bF (CovariantSobolev.tensorRank 0 i) ψ hψ hψK (hψV.trans hVW)
  have hAdjV : tsupport adj ⊆ V := ha.2.2.trans hψV
  have hp := LocalWeightedLpTests.compact_test_memLp V ρ hV hρ ψ hψ hψK hψV
  have hpa := LocalWeightedLpTests.compact_test_memLp V ρ hV hρ adj ha.1 ha.2.1 hAdjV
  have hComp (n : ℕ) : inner ℝ (l j' n) (hp.toLp ψ) =
      inner ℝ (l j n) (hpa.toLp adj) := by
    rw [inner_lp_read _ ψ hp,inner_lp_read _ adj hpa]
    have hs := AdjointHigherCovariantJets.smoothJetTensor_succ E J g A D (T n) (hT n) i
    have hG := AdjointTensorChartGreen.firstTensor_chart_weighted_green E J g A D q₀ bF
      (CovariantSobolev.tensorRank 0 i)
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D (T n) (hT n) i)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D (T n) (hT n) i)
      ψ hψ hψK (hψV.trans hVW)
    have hG' : (∫ z, inner ℝ (F j' n z) (ψ z) ∂μW) =
        ∫ z, inner ℝ (F j n z) (adj z) ∂μW := by
      change (∫ z, inner ℝ (AdjointTensorChartReadout.localReadout E J g q₀ bF
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D (T n) (hT n) (i+1)) z)
        (ψ z) ∂μW) = _
      rw [hs]
      exact hG
    calc
      _ = ∫ z, inner ℝ (F j' n z) (ψ z) ∂σ := by
        apply integral_congr_ae
        filter_upwards [hRead j' n] with z hz
        rw [hz]
      _ = ∫ z, inner ℝ (F j' n z) (ψ z) ∂μW := by
        rw [← hWV]
        exact test_integral_restrict μW V _ ψ hψV
      _ = ∫ z, inner ℝ (F j n z) (adj z) ∂μW := hG'
      _ = ∫ z, inner ℝ (F j n z) (adj z) ∂σ := by
        rw [← hWV]
        exact (test_integral_restrict μW V _ adj hAdjV).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hRead j n] with z hz
        rw [hz]
  have hLimL := (hLim j').inner (𝕜 := ℝ) (tendsto_const_nhds (x := hp.toLp ψ))
  have hLimR := (hLim j).inner (𝕜 := ℝ) (tendsto_const_nhds (x := hpa.toLp adj))
  have he := tendsto_nhds_unique hLimL
    (hLimR.congr (fun n => (hComp n).symm))
  rw [inner_lp_read _ ψ hp,inner_lp_read _ adj hpa] at he
  exact he

run_cmd recordBoundary "TRUE_COVARIANT_GREEN_PASSES_TO_THE_SMALLER_CHART_CLOSURE"

private theorem chart_zero_limit_eq
    {M N Z C H : Type*} [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup C] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure M} {σ : Measure N} {g : M → N} (hg : MeasurePreserving g μ σ)
    (L R : M → Z →L[ℝ] H)
    (x y : ℕ → Lp Z 2 μ) (xLim yLim : Lp Z 2 μ)
    (l r : ℕ → Lp C 2 σ) (lLim rLim : Lp C 2 σ)
    (hx : Tendsto x atTop (𝓝 xLim)) (hy : Tendsto y atTop (𝓝 yLim))
    (hl : Tendsto l atTop (𝓝 lLim)) (hr : Tendsto r atTop (𝓝 rLim))
    (hL : ∀ᵐ q ∂μ, Function.Injective (L q))
    (hY : ∀ᵐ q ∂μ, L q (xLim q) = R q (yLim q))
    (z : ℕ → M → Z)
    (hZ : ∀ n, ∀ᵐ q ∂μ, L q (z n q) = R q (y n q))
    (hD : ∀ n, ∀ᵐ q ∂μ, ‖l n (g q) - r n (g q)‖ = ‖x n q - z n q‖) :
    lLim = rLim := by
  obtain ⟨s,hs,hS⟩ := lp_ae_pair_limit hg hl hx
  obtain ⟨t,ht,hT⟩ := lp_ae_pair_limit hg (hr.comp hs.tendsto_atTop) (hy.comp hs.tendsto_atTop)
  apply (Lp.isometry_compMeasurePreserving (E := C) (p := (2 : ℝ≥0∞)) hg).injective
  apply Lp.ext
  filter_upwards [hL,hY,ae_all_iff.2 hZ,ae_all_iff.2 hD,hS,hT,
    Lp.coeFn_compMeasurePreserving lLim hg,Lp.coeFn_compMeasurePreserving rLim hg]
    with q hLq hEq hZq hDq hSq hTq hLeft hRight
  have hEmb : Topology.IsEmbedding (L q) :=
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hLq)).isEmbedding
  have hPull : Tendsto (fun n => z (s (t n)) q) atTop (𝓝 (xLim q)) := by
    apply hEmb.tendsto_nhds_iff.mpr
    have hm := ((R q).continuous.tendsto (yLim q)).comp hTq.2
    have h := hm.congr (fun n => (hZq (s (t n))).symm)
    rwa [← hEq] at h
  have hqL := hSq.1.comp ht.tendsto_atTop
  have hqX := hSq.2.comp ht.tendsto_atTop
  have h := tendsto_nhds_unique ((hqL.sub hTq.1).norm)
    (((hqX.sub hPull).norm).congr (fun n => (hDq (s (t n))).symm))
  rw [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at h
  exact hLeft.trans (h.trans hRight.symm)

run_cmd recordBoundary "ACTUAL_ZERO_READ_DETERMINES_THE_SMALLER_CHART_LIMIT"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_time_shift_preserves_local_native_jet_norms_of_matching_completed_values :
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
  S.GeometryConditions →
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a)
          (p0 : UnitS3 × Completion.PositiveTime)
          (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          let μ := (S.measure : Measure P);
          let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
          ∃ f : OpenPartialHomeomorph P P,
            f.source = region e ∧ f.target = tail ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
            (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q v w =
                S.metricData.metric.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) ∧
            (∀ z : Cyl e, f (cyl e z).val =
              (cyl e (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)).val) ∧
            (∀ q ∈ region e, readTime e (f q) = readTime e q + a ∧
               0 < S.weight q ∧ S.weight (f q) = Real.exp (κ * a) * S.weight q ∧
                 (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹) ∧
            let push : P → P := by classical exact (region e).piecewise f id;
            let pull : P → P := by classical exact tail.piecewise f.symm id;
            MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) ∧
            MeasurePreserving pull (μ.restrict tail) (μ.restrict (region e)) ∧
            (∀ A : Set ℝ, MeasurableSet A →
              let src := {q : P | q ∈ region e ∧ readTime e q ∈ A};
              let dst := {q : P | q ∈ tail ∧ readTime e q - a ∈ A};
              MeasurableSet src ∧ MeasurableSet dst ∧
              MeasurePreserving push (μ.restrict src) (μ.restrict dst) ∧
              MeasurePreserving pull (μ.restrict dst) (μ.restrict src)) ∧
            let Adj := ASDAdjoint.Fiber S.bundle;
            let ad := ASDAdjoint.AdjointModel;
            let b := ASDDomains.coefficientBasis;
            let I := AdjointModelIdentification.modelIdentification.val;
            let Z := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
            let Zero := fun (q : P) (a : Tensor) =>
              CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad
                S.metricData.metric q b (a q);
            let J := S.adjoint;
            let Xs := ASDDomains.SobolevJetSet S.bundle J S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 2;
            let Js := ASDDomains.JetSpace S.measure 0 2;
            ∃ Read : P → Z →L[ℝ] SU2HilbertTrace.HilbertSU2,
              (∀ q ∈ region e, Function.Injective (Read q)) ∧
              (∀ q ∈ region e, ∀ (a : Tensor),
                Read q (Zero q a) = I (originalActualAdjointEndCoefficient S.bundle e q (a q 0))) ∧
              ∀ (X : Submodule ℝ Js), (X : Set Js) = Xs →
                ∀ (U : Set P), IsOpen U → U ⊆ region e →
                ∀ (x y : X),
                  (fun q : P => Read q (x.val.ofLp 0 q)) =ᵐ[μ.restrict U]
                    (fun q : P => Read (f q) (y.val.ofLp 0 (f q))) →
                  ∀ j : Fin 3,
                    (fun q : P => ‖x.val.ofLp j q‖) =ᵐ[μ.restrict U]
                      (fun q : P => ‖y.val.ofLp j (f q)‖)
:= by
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
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap hGeom reducible hWeight region readTime
    hOpen hRegion hTime
  obtain ⟨cyl, hPoint, hCylTime, hMeasure, hShiftSupply⟩ :=
    OriginalASDTimeTranslationPreservesTheSameMeasuredEndAndWeightRatio.literal_physical_time_translation_preserves_each_slab_measure_and_exact_weight_ratio
      S hGeom reducible hWeight region readTime hOpen hRegion hTime
  refine ⟨cyl, hPoint, hCylTime, hMeasure, ?_⟩
  intro e a ha p0 hp0 κ μ tail
  obtain ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, hPush, hPull, hSlab⟩ :=
    hShiftSupply e a ha p0 hp0
  refine ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, ?_⟩
  intro push pull
  refine ⟨hPush, hPull, hSlab, ?_⟩
  intro Adj ad b I Z Tensor Zero J Xs Js
  obtain ⟨Read,hReadInjective,hRead⟩ := exact_zero_read S e
  have hinj (q : P) (hq : q ∈ region e) : Function.Injective (Read q) := by
    apply hReadInjective
    obtain ⟨z,hz,_,rfl⟩ := (hRegion e q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle e z hz
  refine ⟨Read,hinj,fun q _ T => hRead q T,?_⟩
  intro X hX U hU hUreg x y hEqual
  have hmap : Set.MapsTo f (region e) (region e) := by
    intro q hq
    have hfq := f.map_source (hSource.symm ▸ hq)
    rw [hTarget] at hfq
    exact hfq.1
  let native (z : Cyl e) : UnitS3 × Completion.PositiveTime :=
    (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
  let shift (z : Cyl e) : Cyl e :=
    (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)
  have hEndInj : Function.Injective (endMap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hForward (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)) :
      f (ASDGeometry.endPoint G e z hz) =
        ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G e z hz a ha) := by
    have hq : ASDGeometry.endPoint G e z hz ∈ region e :=
      (hRegion e _).mpr ⟨z,hz,ht,rfl⟩
    let cz := (cyl e).symm ⟨ASDGeometry.endPoint G e z hz,hq⟩
    have hc : (cyl e cz).val = ASDGeometry.endPoint G e z hz :=
      congrArg Subtype.val ((cyl e).apply_symm_apply ⟨_,hq⟩)
    have hn : native cz = z := hEndInj
      ((hPoint e cz).symm.trans (congrArg Subtype.val hc))
    calc
      f (ASDGeometry.endPoint G e z hz) = f (cyl e cz).val :=
        congrArg (fun q => f q) hc.symm
      _ = (cyl e (shift cz)).val := hShift cz
      _ = _ := by
        apply Subtype.ext
        refine (hPoint e (shift cz)).trans ?_
        exact congrArg (fun w => endMap e (originalCylinderTimeShift a ha w)) hn
  run_tac liftM (recordBoundary "ORIGINAL_SAME_SHIFT_AND_ZERO_READ_SUPPLIES")
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure A D 0 2
  let jet := ASDDomains.jetMap S.bundle J S.atlas g S.measure A D 0 2
  have hDense (p : X) : ∃ c : ℕ → Core, Tendsto (jet ∘ c) atTop (𝓝 p.val) := by
    have hp : p.val ∈ closure (Set.range jet) := by
      change p.val ∈ Xs
      rw [← hX]
      exact p.property
    obtain ⟨seq,hseq,hlim⟩ := mem_closure_iff_seq_limit.mp hp
    choose c hc using hseq
    have hE : jet ∘ c = seq := funext hc
    refine ⟨c,?_⟩
    rw [hE]
    exact hlim
  obtain ⟨cx,hcx⟩ := hDense x
  obtain ⟨cy,hcy⟩ := hDense y
  let Tx (n : ℕ) : Tensor := (cx n).val.val
  let Ty (n : ℕ) : Tensor := (cy n).val.val
  have hTx (n : ℕ) : CovariantSobolev.SmoothTensor ad (Tx n) := (cx n).val.property.1
  have hTy (n : ℕ) : CovariantSobolev.SmoothTensor ad (Ty n) := (cy n).val.property.1
  let Pslot (j : Fin 3) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j.val
  let slice (j : Fin 3) : Js → Lp (Pslot j) 2 μ := fun z => z.ofLp j
  have hSlice (j : Fin 3) : Continuous (slice j) :=
    PiLp.continuous_apply (2 : ℝ≥0∞)
      (fun i : Fin 3 => Lp (Pslot i) 2 μ) j
  let WJ (T : Tensor) (j : Fin 3) := CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) T j.val
  have hCx (j : Fin 3) (n : ℕ) : (fun q : P => slice j (jet (cx n)) q) =ᵐ[μ] WJ (Tx n) j :=
    MemLp.coeFn_toLp ((cx n).val.property.2 j)
  have hCy (j : Fin 3) (n : ℕ) : (fun q : P => slice j (jet (cy n)) q) =ᵐ[μ] WJ (Ty n) j :=
    MemLp.coeFn_toLp ((cy n).val.property.2 j)
  have hJetRead (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : Fin 3) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g A D T hT j.val q) = WJ T j q :=
    congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle J g A D T hT j.val) q
  have hZeroJet (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      WJ T 0 q = Zero q T := by
    rw [← hJetRead T hT 0 q]
    change CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g A D T hT 0 q) = _
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  have hCoefNorm (q : P) (hq : q ∈ region e) (v : Adj q) :
      ‖originalActualAdjointEndCoefficient S.bundle e q v‖ = ‖v‖ := by
    obtain ⟨z,hz,_,hzq⟩ := (hRegion e q).mp hq
    subst q
    exact original_actual_adjoint_end_coefficient_norm S.bundle e z hz v
  let Tnorm (j : Fin 3) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := Adj)
      (p := CovariantSobolev.tensorRank 0 j.val) ad g q b
  have hEndNorm (j : Fin 3) (q : P) (hq : q ∈ region e)
      (y₀ : ContinuousMultilinearMap ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank 0 j.val) => TangentSpace (𝓡 4) q) (Adj q))
      (y₁ : ContinuousMultilinearMap ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank 0 j.val) => TangentSpace (𝓡 4) (f q)) (Adj (f q)))
      (h : ∀ v, originalActualAdjointEndCoefficient S.bundle e q (y₀ v) =
        originalActualAdjointEndCoefficient S.bundle e (f q)
          (y₁ (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)))) :
      ‖Tnorm j q y₀‖ = ‖Tnorm j (f q) y₁‖ := by
    symm
    apply original_actual_CFC_tensor_norm_invariant_under_native_isometry
      S.bundle J g q (f q) (mfderiv (𝓡 4) (𝓡 4) f q) (hMetric q hq) b y₀ y₁
    intro v
    exact (hCoefNorm (f q) (hmap hq) _).symm.trans
      ((congrArg norm (h v).symm).trans (hCoefNorm q hq _))
  run_tac liftM (recordBoundary "EXACT_NATIVE_CORE_SEQUENCES_AND_COVARIANT_READS")

  have hLocal (q₀ : P) (hq₀ : q₀ ∈ U) :
      ∃ B : Set P, IsOpen B ∧ q₀ ∈ B ∧ B ⊆ U ∧
        ∀ j : Fin 3, (fun q : P => ‖x.val.ofLp j q‖) =ᵐ[μ.restrict B]
          (fun q : P => ‖y.val.ofLp j (f q)‖) := by
    obtain ⟨β,_,hβU⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q₀).mem_iff.mp (hU.mem_nhds hq₀)
    let χ : P → ℝ := β
    have hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ := β.contMDiff
    obtain ⟨O,hOsub,hO,hqO⟩ := mem_nhds_iff.mp β.eventuallyEq_one
    let ec := extChartAt (𝓡 4) q₀
    let W := AdjointTensorChartReadout.chartDomain S.bundle J q₀
    let V := W ∩ ec.symm ⁻¹' (U ∩ O)
    have hW : IsOpen W := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle J q₀
    have hVW : V ⊆ W := inter_subset_left
    have hV : IsOpen V :=
      ((continuousOn_extChartAt_symm q₀).mono (fun _ hz => hz.1)).isOpen_inter_preimage hW (hU.inter hO)
    let B := ec.source ∩ ec ⁻¹' V
    have hB : IsOpen B :=
      (continuousOn_extChartAt q₀).isOpen_inter_preimage (isOpen_extChartAt_source q₀) hV
    have hqB : q₀ ∈ B := by
      have hqS := mem_extChartAt_source (I := 𝓡 4) q₀
      refine ⟨hqS, ⟨ec.map_source hqS,?_⟩,?_⟩
      · change ec.symm (ec q₀) ∈ (trivializationAt ad Adj q₀).baseSet
        rw [ec.left_inv hqS]
        exact mem_baseSet_trivializationAt _ _ q₀
      · change ec.symm (ec q₀) ∈ U ∩ O
        rw [ec.left_inv hqS]
        exact ⟨hq₀,hqO⟩
    have hBsub (q : P) (hq : q ∈ B) : q ∈ U ∩ O := by
      have hh := (hq.2 : ec q ∈ V).2
      change ec.symm (ec q) ∈ U ∩ O at hh
      rwa [ec.left_inv hq.1] at hh
    have hBUG : B ⊆ U := fun q hq => (hBsub q hq).1
    have hBreg : B ⊆ region e := hBUG.trans hUreg
    have hOne (q : P) (hq : q ∈ B) : ∀ᶠ z in 𝓝 q, χ z = 1 := by
      have hNear : ∀ᶠ z in 𝓝 q, z ∈ O := hO.mem_nhds (hBsub q hq).2
      exact hNear.mono (fun _ hz => hOsub hz)
    refine ⟨B,hB,hqB,hBUG,?_⟩
    let μB : Measure P := μ.restrict B
    let ρ := AdjointCoordinateDensity.density G g q₀
    let σ := LocalWeightedMatrixIBP.localWeightedVolume V ρ
    have hEc : AEMeasurable ec μB :=
      (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source q₀ S.measure).mono_set inter_subset_left
    have hMap : Measure.map ec μB = σ :=
      MetricVolumeChartRestriction.metricVolume_map_restrict_open g q₀ S.measure hGeom.volume V hV
        (fun z hz => (hVW hz).1)
    have hC : MeasurePreserving (hEc.mk ec) μB σ :=
      ⟨hEc.measurable_mk, (Measure.map_congr hEc.ae_eq_mk.symm).trans hMap⟩
    have hDread : ∀ᵐ q ∂μB, hEc.mk ec q = ec q := hEc.ae_eq_mk.symm
    have hBR (j : Fin 3) (v : Lp (Pslot j) 2 μ) :
        (fun q => restrictLp μ B v q) =ᵐ[μB] (fun q => v q) :=
      restrictLp_read B v
    have hLe : μB ≤ μ.restrict (region e) := Measure.restrict_mono_set μ hBreg
    let shiftLp (j : Fin 3) (v : Lp (Pslot j) 2 μ) : Lp (Pslot j) 2 μB :=
      restrictLpOfLe hLe (Lp.compMeasurePreserving push hPush (restrictLp μ tail v))
    have hShiftLp (j : Fin 3) : Continuous (shiftLp j) :=
      (restrictLpOfLe hLe).continuous.comp
        ((Lp.isometry_compMeasurePreserving (E := Pslot j) (p := (2 : ℝ≥0∞)) hPush).continuous.comp
          (restrictLp μ tail).continuous)
    have hShiftRead (j : Fin 3) (v : Lp (Pslot j) 2 μ) :
        (fun q => shiftLp j v q) =ᵐ[μB] (fun q => v (f q)) := by
      have hv := restrictLpOfLe_read hLe (Lp.compMeasurePreserving push hPush (restrictLp μ tail v))
      have hB' := hPush.quasiMeasurePreserving.ae (restrictLp_read tail v)
      have hc := Lp.coeFn_compMeasurePreserving (restrictLp μ tail v) hPush
      filter_upwards [hv,hc.filter_mono (ae_mono hLe),hB'.filter_mono (ae_mono hLe),
        ae_restrict_mem hB.measurableSet] with q hvq hcq hBq hqB'
      have hqp : push q = f q := Set.piecewise_eq_of_mem _ _ _ (hBreg hqB')
      exact hvq.trans (hcq.trans (hBq.trans (congrArg (fun s => v s) hqp)))
    have hQMP : ∀ {p : P → Prop}, (∀ᵐ q ∂μ, p q) → ∀ᵐ q ∂μB, p (f q) := by
      intro p hp
      have he := hPush.quasiMeasurePreserving.ae (ae_restrict_of_ae (s := tail) hp)
      filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono_set _ hBreg)),
        ae_restrict_mem hB.measurableSet] with q hq hqb
      have hqp : push q = f q := Set.piecewise_eq_of_mem _ _ _ (hBreg hqb)
      exact hqp ▸ hq
    let xp (j : Fin 3) (n : ℕ) := restrictLp μ B (slice j (jet (cx n)))
    let yp (j : Fin 3) (n : ℕ) := shiftLp j (slice j (jet (cy n)))
    let xLim (j : Fin 3) := restrictLp μ B (slice j x.val)
    let yLim (j : Fin 3) := shiftLp j (slice j y.val)
    have hxLim (j : Fin 3) : Tendsto (xp j) atTop (𝓝 (xLim j)) :=
      ((restrictLp μ B).continuous.tendsto _).comp (((hSlice j).tendsto _).comp hcx)
    have hyLim (j : Fin 3) : Tendsto (yp j) atTop (𝓝 (yLim j)) :=
      ((hShiftLp j).tendsto _).comp (((hSlice j).tendsto _).comp hcy)
    have hxp (j : Fin 3) (n : ℕ) : (fun q => xp j n q) =ᵐ[μB] WJ (Tx n) j :=
      (hBR j _).trans (ae_restrict_of_ae (hCx j n))
    have hyp (j : Fin 3) (n : ℕ) : (fun q => yp j n q) =ᵐ[μB] (fun q => WJ (Ty n) j (f q)) :=
      (hShiftRead j _).trans (hQMP (hCy j n))
    let Tp (n : ℕ) : Tensor :=
      fun q => χ q • originalActualAdjointTensorPullback S.bundle J e f (Ty n) q
    have hTp (n : ℕ) : CovariantSobolev.SmoothTensor ad (Tp n) :=
      original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle J e (region e)
        (hOpen e) (hRegion e) f hSource hmap hf hfi χ hχ (hβU.trans hUreg) (Ty n) (hTy n)
    have hTread (n : ℕ) (q : P) (hq : q ∈ B) :=
      actual_smooth_pullback_norms S hGeom e (region e) (hOpen e) (hRegion e)
        a ha f hSource hf hfi hMetric hForward (Ty n) (Tp n) (hTy n) (hTp n) q (hBreg hq)
        (by
          filter_upwards [hOne q hq] with y hy
          change χ y • originalActualAdjointTensorPullback S.bundle J e f (Ty n) y = _
          rw [hy]
          ext v
          simp
          rfl)
    run_tac liftM (recordBoundary "SAME_LOCAL_PLATEAU_AND_EXACT_RESTRICTED_TIME_L2")
    let r := ASDDomains.coefficientDimension
    let bF : OrthonormalBasis (Fin r) ℝ ad := stdOrthonormalBasis ℝ ad
    let JT (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : Fin 3) :=
      AdjointHigherCovariantJets.smoothJetTensor S.bundle J g A D T hT j.val
    let F (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : Fin 3) :=
      AdjointTensorChartReadout.localReadout S.bundle J g q₀ bF (JT T hT j)
    have hFn (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : Fin 3)
        (q : P) (hq : q ∈ B) :
        ‖F T hT j (ec q)‖ = ‖WJ T j q‖ := by
      have he :=
        AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle J g q₀ bF b
          (JT T hT j) (ec q) (hVW hq.2)
      change ‖F T hT j (ec q)‖ =
        ‖Tnorm j (ec.symm (ec q)) (JT T hT j (ec.symm (ec q)))‖ at he
      rw [ec.left_inv hq.1,hJetRead T hT j q] at he
      exact he
    have hFd (T Q : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
        (hQ : CovariantSobolev.SmoothTensor ad Q) (j : Fin 3) (q : P) (hq : q ∈ B) :
        ‖F T hT j (ec q) - F Q hQ j (ec q)‖ =
          ‖Tnorm j q (JT T hT j q - JT Q hQ j q)‖ := by
      have he :=
        AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle J g q₀ bF b
          (JT T hT j - JT Q hQ j) (ec q) (hVW hq.2)
      let Gnorm (p : P) := ‖Tnorm j p ((JT T hT j - JT Q hQ j) p)‖
      change ‖AdjointTensorChartReadout.localReadout S.bundle J g q₀ bF
        (JT T hT j - JT Q hQ j) (ec q)‖ = Gnorm (ec.symm (ec q)) at he
      rw [ec.left_inv hq.1] at he
      simpa only [F,Gnorm,map_sub,Pi.sub_apply] using he
    have hPT (n : ℕ) (j : Fin 3) (q : P) (hq : q ∈ B) :
        ‖WJ (Tp n) j q‖ = ‖WJ (Ty n) j (f q)‖ := by
      rw [← hJetRead (Tp n) (hTp n) j q,← hJetRead (Ty n) (hTy n) j (f q)]
      exact hEndNorm j q (hBreg hq) _ _ ((hTread n q hq).2 j.val)
    have hPTd (n m : ℕ) (j : Fin 3) (q : P) (hq : q ∈ B) :
        ‖Tnorm j q (JT (Tp n) (hTp n) j q - JT (Tp m) (hTp m) j q)‖ =
        ‖Tnorm j (f q) (JT (Ty n) (hTy n) j (f q) - JT (Ty m) (hTy m) j (f q))‖ := by
      apply hEndNorm j q (hBreg hq)
      intro v
      have hn := (hTread n q hq).2 j.val v
      have hm := (hTread m q hq).2 j.val v
      simp only [← original_actual_adjoint_end_coefficient_linear_full_value,
        sub_apply,map_sub] at hn hm ⊢
      exact congrArg₂ (· - ·) hn hm
    have hFxn (j : Fin 3) (n : ℕ) :
        ∀ᵐ q ∂μB, ‖F (Tx n) (hTx n) j (hEc.mk ec q)‖ = ‖xp j n q‖ := by
      filter_upwards [hDread,hxp j n,ae_restrict_mem hB.measurableSet] with q he hq hqB'
      rw [he,hq]
      exact hFn _ _ _ _ hqB'
    have hFxd (j : Fin 3) (n m : ℕ) : ∀ᵐ q ∂μB,
        ‖F (Tx n) (hTx n) j (hEc.mk ec q) - F (Tx m) (hTx m) j (hEc.mk ec q)‖ =
          ‖xp j n q - xp j m q‖ := by
      filter_upwards [hDread,hxp j n,hxp j m,ae_restrict_mem hB.measurableSet]
        with q he hn hm hqB'
      rw [he,hn,hm,hFd _ _ _ _ _ _ hqB']
      simp only [Tnorm,map_sub,hJetRead,JT]
    have hFyn (j : Fin 3) (n : ℕ) :
        ∀ᵐ q ∂μB, ‖F (Tp n) (hTp n) j (hEc.mk ec q)‖ = ‖yp j n q‖ := by
      filter_upwards [hDread,hyp j n,ae_restrict_mem hB.measurableSet] with q he hq hqB'
      rw [he,hq]
      exact (hFn _ _ _ _ hqB').trans (hPT n j q hqB')
    have hFyd (j : Fin 3) (n m : ℕ) : ∀ᵐ q ∂μB,
        ‖F (Tp n) (hTp n) j (hEc.mk ec q) - F (Tp m) (hTp m) j (hEc.mk ec q)‖ =
          ‖yp j n q - yp j m q‖ := by
      filter_upwards [hDread,hyp j n,hyp j m,ae_restrict_mem hB.measurableSet]
        with q he hn hm hqB'
      rw [he,hn,hm,hFd _ _ _ _ _ _ hqB',hPTd n m j q hqB']
      simp only [Tnorm,map_sub,hJetRead,JT]
    obtain ⟨LX,LXlim,hLX,hLXlim,hLXnorm,hLXgreen⟩ :=
      smooth_jet_completion_in_one_chart S q₀ V hV hVW (hEc.mk ec) hC Tx hTx xp xLim hxLim hFxn hFxd
    obtain ⟨LY,LYlim,hLY,hLYlim,hLYnorm,hLYgreen⟩ :=
      smooth_jet_completion_in_one_chart S q₀ V hV hVW (hEc.mk ec) hC Tp hTp yp yLim hyLim hFyn hFyd
    run_tac liftM (recordBoundary "BOTH_TRUE_SMOOTH_JET_FAMILIES_ON_THE_SAME_SMALLER_CHART")
    have hDiff (n : ℕ) : ∀ᵐ q ∂μB,
        ‖LX 0 n (hEc.mk ec q) - LY 0 n (hEc.mk ec q)‖ = ‖xp 0 n q - WJ (Tp n) 0 q‖ := by
      filter_upwards [hC.quasiMeasurePreserving.ae (hLX 0 n),hC.quasiMeasurePreserving.ae (hLY 0 n),
        hDread,hxp 0 n,ae_restrict_mem hB.measurableSet]
        with q hxq hyq he hp hqB'
      change LX 0 n (hEc.mk ec q) = F (Tx n) (hTx n) 0 (hEc.mk ec q) at hxq
      change LY 0 n (hEc.mk ec q) = F (Tp n) (hTp n) 0 (hEc.mk ec q) at hyq
      rw [hxq,hyq,he,hp,hFd _ _ _ _ _ _ hqB']
      simp only [Tnorm,map_sub,hJetRead,JT]
    have hClr (n : ℕ) : ∀ᵐ q ∂μB,
        Read q (WJ (Tp n) 0 q) = Read (f q) (yp 0 n q) := by
      filter_upwards [hyp 0 n,ae_restrict_mem hB.measurableSet] with q hYq hqB'
      rw [hYq,hZeroJet (Tp n) (hTp n) q,hZeroJet (Ty n) (hTy n) (f q)]
      change Read q (Zero q (Tp n)) = Read (f q) (Zero (f q) (Ty n))
      rw [hRead q (Tp n),hRead (f q) (Ty n)]
      exact congrArg I (hTread n q hqB').1
    have hEqRestrict : ∀ᵐ q ∂μB, Read q (xLim 0 q) = Read (f q) (yLim 0 q) := by
      filter_upwards [(hBR 0 (slice 0 x.val)), hShiftRead 0 (slice 0 y.val),
        hEqual.filter_mono (ae_mono (Measure.restrict_mono_set _ hBUG))] with q hxq hyq he
      exact (congrArg (Read q) hxq).trans (he.trans (congrArg (Read (f q)) hyq.symm))
    have h0 : LXlim (0 : Fin 3) = LYlim (0 : Fin 3) :=
      chart_zero_limit_eq hC Read (fun q => Read (f q))
        (xp 0) (yp 0) (xLim 0) (yLim 0) (LX 0) (LY 0) (LXlim 0) (LYlim 0)
        (hxLim 0) (hyLim 0) (hLXlim 0) (hLYlim 0)
        ((ae_restrict_mem hB.measurableSet).mono (fun q hq => hinj q (hBreg hq)))
        hEqRestrict (fun n q => WJ (Tp n) 0 q) hClr hDiff
    have hAll (i : ℕ) (hi : i < 3) : LXlim ⟨i,hi⟩ = LYlim ⟨i,hi⟩ := by
      induction i with
      | zero => exact h0
      | succ i ih =>
        exact two_local_weak_slots_agree hV ρ
          ((AdjointCoordinateDensity.density_contDiffOn g q₀).mono (fun _ hz => (hVW hz).1)).continuousOn
          (AdjointTensorChartGreen.chartAdjoint S.bundle J g A D q₀ bF
            (CovariantSobolev.tensorRank 0 i))
          _ _ _ _ (ih (Nat.lt_trans (Nat.lt_succ_self i) hi)) (hLXgreen i hi) (hLYgreen i hi)
    intro j
    filter_upwards [hLXnorm j,hLYnorm j,hBR j (slice j x.val),hShiftRead j (slice j y.val)] with q hL hR hxq hyq
    rw [← hxq,← hyq,← hL,← hR, hAll j.val j.isLt]

  run_tac liftM (recordBoundary "MATCHED_ZERO_READS_GIVE_ALL_ORIGINAL_LOCAL_JET_NORMS")
  choose B hB hqB hBU hBN using fun q : U => hLocal q.val q.property
  have hCov : U ⊆ ⋃ q : U, B q := fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hqB ⟨q,hq⟩⟩
  obtain ⟨I,hI,hCI⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover B hB hCov
  letI : Countable I := hI.to_subtype
  have hUnion : (⋃ q : I, B q.val) = U := by
    apply Subset.antisymm
    · exact iUnion_subset (fun q => hBU q.val)
    · intro q hq
      obtain ⟨w,hw⟩ := mem_iUnion.mp (hCI hq)
      obtain ⟨hwI,hwB⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨⟨w,hwI⟩,hwB⟩
  intro j
  rw [← hUnion,ae_eq_restrict_iUnion_iff]
  exact fun q => hBN q.val j

run_cmd recordBoundary "SAME_SHIFT_ON_THE_ORIGINAL_COMPLETED_JETS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
