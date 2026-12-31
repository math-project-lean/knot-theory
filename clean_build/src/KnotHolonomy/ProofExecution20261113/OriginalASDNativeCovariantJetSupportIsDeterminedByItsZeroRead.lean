import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1319:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9aaf59fc69a6_B1319_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open scoped InnerProductSpace

private def restrictLp {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure X) (D : Set X) :
    Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict D) :=
  Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ))

private theorem restrictLp_read {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} (D : Set X) (f : Lp F 2 μ) :
    (fun p => restrictLp μ D f p) =ᵐ[μ.restrict D] fun p => f p :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)) f

private theorem restrictLp_norm {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} (D : Set X) (f : Lp F 2 μ) :
    ‖restrictLp μ D f‖ = (eLpNorm (fun p => f p) 2 (μ.restrict D)).toReal := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (restrictLp_read D f))

private theorem restrictLp_zero_iff {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} (D : Set X) (f : Lp F 2 μ) :
    restrictLp μ D f = 0 ↔ ∀ᵐ x ∂μ.restrict D, f x = 0 := by
  constructor
  · intro h
    have hread := restrictLp_read D f
    rw [h] at hread
    filter_upwards [hread,Lp.coeFn_zero F (2 : ℝ≥0∞) (μ.restrict D)] with x hx hz
    exact hx.symm.trans hz
  · intro h
    apply Lp.ext
    filter_upwards [h,restrictLp_read D f,Lp.coeFn_zero F (2 : ℝ≥0∞) (μ.restrict D)] with x hx hr hz
    exact hr.trans (hx.trans hz.symm)

private theorem localWeightedVolume_restrict {W V : Set (Model 4)}
    (ρ : Model 4 → ℝ) (hV : MeasurableSet V) (hVW : V ⊆ W) :
    (LocalWeightedMatrixIBP.localWeightedVolume W ρ).restrict V =
      LocalWeightedMatrixIBP.localWeightedVolume V ρ := by
  unfold LocalWeightedMatrixIBP.localWeightedVolume
  rw [restrict_withDensity hV,Measure.restrict_restrict_of_subset hVW]

private theorem compact_test_integral_restriction {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure (Model 4)) (V : Set (Model 4)) (v ψ : Model 4 → F) (hψ : tsupport ψ ⊆ V) :
    (∫ x, inner ℝ (v x) (ψ x) ∂(μ.restrict V)) =
      ∫ x, inner ℝ (v x) (ψ x) ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hψ hs))
  rw [hz,inner_zero_right]

run_cmd recordBoundary "RESTRICTED_L2_AND_COMPACT_TEST_LOCALITY"

private theorem dense_subtype_of_core_range {C H : Type*} [TopologicalSpace C] [TopologicalSpace H]
    (f : C → H) :
    DenseRange (fun c : C => (⟨f c,subset_closure (Set.mem_range_self c)⟩ : closure (Set.range f))) := by
  change DenseRange (Set.inclusion (subset_closure (s := Set.range f)) ∘ Set.rangeFactorization f)
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

set_option maxHeartbeats 5000000 in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
private theorem same_restricted_native_slot_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let r := ASDDomains.coefficientDimension
    let bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel :=
      stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    ∀ (a : P) (V : Set (Model 4)), IsOpen V → V ⊆ AdjointTensorChartReadout.chartDomain E J a →
      let e := extChartAt (𝓡 4) a
      let Psmall := e.source ∩ e ⁻¹' V
      let μW := LocalWeightedMatrixIBP.localWeightedVolume
        (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)
      ∀ (j : Fin (k + 1)) (x : ASDDomains.Sobolev E J S.atlas g μ A D 0 k),
        ‖restrictLp μW V
          (AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ A D 0 k hGeom.volume r bF a j x)‖ =
        ‖restrictLp (μ : Measure P) Psmall (x.val.ofLp j)‖ := by
  classical
  intro G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro g μ A D r bF a V hV hVsub e Psmall μW j x
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 k
  let H := ASDDomains.Sobolev E J S.atlas g μ A D 0 k
  let W := AdjointTensorChartReadout.chartDomain E J a
  let ρ := AdjointCoordinateDensity.density G g a
  let μV := LocalWeightedMatrixIBP.localWeightedVolume V ρ
  let μP : Measure P := μ
  let F := AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ A D 0 k hGeom.volume r bF a j
  let ofCore := ASDDomains.ofCore E J S.atlas g μ A D 0 k
  have hDense : DenseRange ofCore :=
    dense_subtype_of_core_range (ASDDomains.jetMap E J S.atlas g μ A D 0 k)
  run_tac liftM (recordBoundary "DENSE_ACTUAL_CORE_IN_THE_SAME_CLOSURE")
  have hF : Continuous F :=
    (AdjointLocalCoreCompletion.sobolevLocalLp_lipschitz E J S.atlas g μ A D 0 k
      hGeom.volume r bF a j).continuous
  have hP : Continuous (fun y : H => y.val.ofLp j) :=
    (PiLp.continuous_apply (2 : ℝ≥0∞) (fun i : Fin (k + 1) =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μP) j).comp
      continuous_subtype_val
  have hSub : V ⊆ e.target := fun z hz => (hVsub hz).1
  have he : AEMeasurable e (μP.restrict Psmall) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_set inter_subset_left
  have hChartMap : Measure.map e (μP.restrict Psmall) = μV :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hGeom.volume V hV hSub
  have hWV : μW.restrict V = μV := localWeightedVolume_restrict ρ hV.measurableSet hVsub
  run_tac liftM (recordBoundary "ORIGINAL_METRIC_MEASURE_ON_THE_SMALLER_CHART")
  let left (y : H) : ℝ := ‖restrictLp μW V (F y)‖
  let right (y : H) : ℝ := ‖restrictLp μP Psmall (y.val.ofLp j)‖
  have hLeftCont : Continuous left := ((restrictLp μW V).continuous.comp hF).norm
  run_tac liftM (recordBoundary "RESTRICTED_LOCAL_NORM_CONTINUOUS")
  have hRightCont : Continuous right := ((restrictLp μP Psmall).continuous.comp hP).norm
  run_tac liftM (recordBoundary "RESTRICTED_NATIVE_NORM_CONTINUOUS")
  let good (y : H) : Prop := left y = right y
  have hGood : IsClosed {y | good y} := isClosed_eq hLeftCont hRightCont
  run_tac liftM (recordBoundary "RESTRICTED_NORM_EQUALITY_IS_CLOSED_ON_THE_SAME_NATIVE_SPACE")
  have hCore (c : Core) : good (ofCore c) := by
    let n := CovariantSobolev.tensorRank 0 j.val
    let LocalSlot := EuclideanSpace ℝ (TensorHSReadout.Index 4 r n)
    let NativeSlot := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
    let tensor := AdjointHigherCovariantJets.smoothJetTensor E J g A D c.val.val c.val.property.1 j.val
    run_tac liftM (recordBoundary "ACTUAL_SMOOTH_CORE_TENSOR_DEFINED")
    let f : Model 4 → LocalSlot := AdjointTensorChartReadout.localReadout E J g a bF tensor
    run_tac liftM (recordBoundary "ACTUAL_LOCAL_CORE_READOUT_DEFINED")
    let p : Lp NativeSlot 2 μP := (ofCore c).val.ofLp j
    run_tac liftM (recordBoundary "ACTUAL_NATIVE_CORE_SLOT_SELECTED")
    have hf0 := AdjointLocalCoreCompletion.coreLocal_memLp E J S.atlas g μ A D 0 k hGeom.volume r bF a j c
    have hf : MemLp f 2 μW := hf0
    run_tac liftM (recordBoundary "ACTUAL_LOCAL_CORE_READOUT_IS_L2")
    have hp : MemLp (fun q => p q) 2 μP := Lp.memLp p
    have hPCoe := ae_restrict_of_ae (s := Psmall) (MemLp.coeFn_toLp (c.val.property.2 j))
    run_tac liftM (recordBoundary "SAME_CORE_REPRESENTATIVES_HAVE_L2")
    have hCore0 := AdjointLocalCoreCompletion.sobolevLocalLp_ofCore E J S.atlas g μ A D 0 k
      hGeom.volume r bF a j c
    have hFRead : F (ofCore c) = hf.toLp f := hCore0
    run_tac liftM (recordBoundary "LITERAL_SMOOTH_CORE_SLOT_AND_CHART_SLOT")
    have hSameNorm : ∀ᵐ q ∂μP.restrict Psmall, ‖f (e q)‖ = ‖p q‖ := by
      have hEcont : ContinuousOn e e.source := continuousOn_extChartAt a
      obtain ⟨O,hO,hOeq⟩ := (continuousOn_iff'.mp hEcont) V hV
      have hDopen : IsOpen Psmall := by
        change IsOpen (e.source ∩ e ⁻¹' V)
        rw [inter_comm,hOeq]
        exact hO.inter (isOpen_extChartAt_source a)
      have hDmeas := hDopen.measurableSet
      filter_upwards [hPCoe,ae_restrict_mem hDmeas] with q hqRead hq
      let old := fun q : P => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (tensor q)
      have hLocal : ‖f (e q)‖ = ‖old (e.symm (e q))‖ :=
        AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF ASDDomains.coefficientBasis tensor
          (e q) (hVsub hq.2)
      have hOld : p q = old q := by
        have hid := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ASDAdjoint.AdjointModel
          g D.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j.val q (tensor q)
          (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D c.val.val
            c.val.property.1 j.val q).symm
        exact hqRead.trans (by simpa only [one_smul] using hid)
      exact hLocal.trans ((congrArg (fun q => ‖old q‖) (e.left_inv hq.1)).trans
        (congrArg norm hOld.symm))
    run_tac liftM (recordBoundary "EXACT_CFC_COEFFICIENT_NORM_AT_EACH_PHYSICAL_POINT")
    have hfV : AEStronglyMeasurable f μV := by
      rw [← hWV]
      exact (hf.restrict V).aestronglyMeasurable
    have hfMap : AEStronglyMeasurable f (Measure.map e (μP.restrict Psmall)) := by
      rw [hChartMap]
      exact hfV
    have hNorm : eLpNorm f 2 μV = eLpNorm p 2 (μP.restrict Psmall) := by
      calc
        _ = eLpNorm (f ∘ e) 2 (μP.restrict Psmall) := by
          rw [← hChartMap]
          exact eLpNorm_map_measure hfMap he
        _ = _ := eLpNorm_congr_norm_ae (hfMap.comp_aemeasurable he)
          (hp.restrict Psmall).aestronglyMeasurable hSameNorm
    run_tac liftM (recordBoundary "WEIGHTED_CHART_PUSHFORWARD_PRESERVES_THE_CFC_NORM")
    have hLocalAe : eLpNorm (fun v => hf.toLp f v) 2 (μW.restrict V) = eLpNorm f 2 (μW.restrict V) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp hf))
    have hLN : ‖restrictLp μW V (F (ofCore c))‖ = (eLpNorm f 2 μV).toReal := by
      calc
        _ = ‖restrictLp μW V (hf.toLp f)‖ := congrArg (fun z => ‖restrictLp μW V z‖) hFRead
        _ = (eLpNorm (fun v => hf.toLp f v) 2 (μW.restrict V)).toReal := restrictLp_norm V _
        _ = (eLpNorm f 2 (μW.restrict V)).toReal := congrArg ENNReal.toReal hLocalAe
        _ = _ := by rw [hWV]
    have hGN : ‖restrictLp μP Psmall ((ofCore c).val.ofLp j)‖ =
        (eLpNorm (fun q => p q) 2 (μP.restrict Psmall)).toReal :=
      restrictLp_norm Psmall p
    exact hLN.trans ((congrArg ENNReal.toReal hNorm).trans hGN.symm)
  exact hDense.induction_on (p := good) x hGood hCore

run_cmd recordBoundary "SAME_RESTRICTED_CFC_NORM_ON_THE_ORIGINAL_CLOSURE"

set_option linter.style.haveILetI false in
private theorem zero_jet_on_the_same_smaller_chart
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    ∀ (a : P) (V : Set (Model 4)), IsOpen V → V ⊆ AdjointTensorChartReadout.chartDomain E J a →
      let e := extChartAt (𝓡 4) a
      let Psmall := e.source ∩ e ⁻¹' V
      let μP : Measure P := μ
      ∀ x : ASDDomains.Sobolev E J S.atlas g μ A D 0 k,
        (∀ᵐ q ∂μP.restrict Psmall, x.val.ofLp 0 q = 0) →
        ∀ j : Fin (k + 1), ∀ᵐ q ∂μP.restrict Psmall, x.val.ofLp j q = 0 := by
  classical
  intro G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro g μ A D a V hV hVsub e Psmall μP x hx j
  let r := ASDDomains.coefficientDimension
  let bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel :=
    stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let W := AdjointTensorChartReadout.chartDomain E J a
  let ρ := AdjointCoordinateDensity.density G g a
  let μW := LocalWeightedMatrixIBP.localWeightedVolume W ρ
  let μV := LocalWeightedMatrixIBP.localWeightedVolume V ρ
  let F := fun i : Fin (k + 1) =>
    AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ A D 0 k hGeom.volume r bF a i x
  have hWV : μW.restrict V = μV := localWeightedVolume_restrict ρ hV.measurableSet hVsub
  have hρ : ContinuousOn ρ V :=
    ((AdjointCoordinateDensity.density_contDiffOn g a).mono (fun z hz => (hVsub hz).1)).continuousOn
  have hNorm (i : Fin (k + 1)) :
      ‖restrictLp μW V (F i)‖ = ‖restrictLp μP Psmall (x.val.ofLp i)‖ :=
    same_restricted_native_slot_norm S hGeom k a V hV hVsub i x
  have hLoc : ∀ (n : ℕ) (hn : n < k + 1), ∀ᵐ z ∂μV, F ⟨n,hn⟩ z = 0 := by
    intro n
    induction n with
    | zero =>
        intro h0
        have hZ : restrictLp μP Psmall (x.val.ofLp (⟨0,h0⟩ : Fin (k + 1))) = 0 :=
          (restrictLp_zero_iff Psmall _).mpr hx
        have hA : restrictLp μW V (F ⟨0,h0⟩) = 0 := norm_eq_zero.mp (by
          rw [hNorm ⟨0,h0⟩,hZ,norm_zero])
        rw [← hWV]
        exact (restrictLp_zero_iff V _).mp hA
    | succ n ih =>
        intro hn
        let hi : n < k + 1 := Nat.lt_trans (Nat.lt_succ_self n) hn
        have hMem : MemLp (fun z => F ⟨n + 1,hn⟩ z) 2 μV := by
          rw [← hWV]
          exact (Lp.memLp (F ⟨n + 1,hn⟩)).restrict V
        apply LocalWeightedTestSeparation.ae_eq_zero_of_smooth_tests V ρ hV hρ _ hMem
        intro ψ hψ hψK hψS
        let adj := AdjointTensorChartGreen.chartAdjoint E J g A D a bF
          (CovariantSobolev.tensorRank 0 n) ψ
        have hSupport : tsupport adj ⊆ V :=
          (AdjointTensorChartGreen.chartAdjoint_smooth_compact_support E J g A D a bF
            (CovariantSobolev.tensorRank 0 n) ψ hψ hψK (hψS.trans hVsub)).2.2.trans hψS
        have hGreen : (∫ z, inner ℝ (F ⟨n + 1,hn⟩ z) (ψ z) ∂μW) =
            ∫ z, inner ℝ (F ⟨n,hi⟩ z) (adj z) ∂μW :=
          AdjointLocalCompletionGreen.sobolevLocalLp_green E J S.atlas g μ A D 0 k
            hGeom.volume r bF a n hn x ψ hψ hψK (hψS.trans hVsub)
        have hLeft : (∫ z, inner ℝ (F ⟨n + 1,hn⟩ z) (ψ z) ∂μV) =
            ∫ z, inner ℝ (F ⟨n + 1,hn⟩ z) (ψ z) ∂μW := by
          rw [← hWV]
          exact compact_test_integral_restriction μW V _ ψ hψS
        have hRight : (∫ z, inner ℝ (F ⟨n,hi⟩ z) (adj z) ∂μV) =
            ∫ z, inner ℝ (F ⟨n,hi⟩ z) (adj z) ∂μW := by
          rw [← hWV]
          exact compact_test_integral_restriction μW V _ adj hSupport
        refine hLeft.trans (hGreen.trans (hRight.symm.trans ?_))
        have hz : (fun z => inner ℝ (F ⟨n,hi⟩ z) (adj z)) =ᵐ[μV] (fun _ => 0) := by
          filter_upwards [ih hi] with z hz
          rw [hz,inner_zero_left]
        exact (integral_congr_ae hz).trans (integral_zero _ _)
  have hSmall : ∀ᵐ z ∂μW.restrict V, F j z = 0 := hWV.symm ▸ hLoc j.val j.isLt
  have hL := (restrictLp_zero_iff V (F j)).mpr hSmall
  have hGlobal : restrictLp μP Psmall (x.val.ofLp j) = 0 := norm_eq_zero.mp (by
    rw [← hNorm j,hL,norm_zero])
  exact (restrictLp_zero_iff Psmall _).mp hGlobal

run_cmd recordBoundary "SAME_SMALLER_CHART_GREEN_TEST_AND_ALL_NATIVE_JET_ORDERS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ k : ℕ,
    let Jnative := ASDDomains.JetSpace μ 0 k;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
    let μp := (μ : Measure P);
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
      (∀ (U : Set P), IsOpen U → ∀ (x y : X),
        (fun p : P => x.val.ofLp 0 p) =ᵐ[μp.restrict U]
          (fun p : P => y.val.ofLp 0 p) →
        ∀ j : Fin (k + 1),
          (fun p : P => x.val.ofLp j p) =ᵐ[μp.restrict U]
            (fun p : P => y.val.ofLp j p)) ∧
      ∀ (A : Set P), IsClosed A → ∀ x : X,
        (∀ᵐ p ∂μp, p ∉ A → x.val.ofLp 0 p = 0) →
        ∀ j : Fin (k + 1), ∀ᵐ p ∂μp, p ∉ A → x.val.ofLp j p = 0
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
  intro E J g Aref Dref b ad μ hGeom k Jnative Xnative μp X hX
  let patches := CountableChartCover.patches (H := Model 4) (F := ASDAdjoint.AdjointModel)
    (V := ASDAdjoint.Fiber E)
  have hAllZero (U : Set P) (hU : IsOpen U) (x : X)
      (hx : ∀ᵐ q ∂μp.restrict U, x.val.ofLp 0 q = 0) (j : Fin (k + 1)) :
      ∀ᵐ q ∂μp.restrict U, x.val.ofLp j q = 0 := by
    have hxNative : x.val ∈ Xnative := by
      rw [← hX]
      exact x.property
    let xn : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k := ⟨x.val,hxNative⟩
    have hCover : (⋃ i, patches i ∩ U) = U := by
      ext q
      constructor
      · intro hq
        obtain ⟨i,hi⟩ := mem_iUnion.mp hq
        exact hi.2
      · intro hq
        obtain ⟨i,hi⟩ :=
          CountableChartCover.patches_cover (H := Model 4) (F := ASDAdjoint.AdjointModel)
            (V := ASDAdjoint.Fiber E) q
        exact mem_iUnion.mpr ⟨i,hi,hq⟩
    have hPatch : ∀ i, ∀ᵐ q ∂μp.restrict (patches i ∩ U), x.val.ofLp j q = 0 := by
      intro i
      cases hc : CountableChartCover.centers (H := Model 4) (F := ASDAdjoint.AdjointModel)
          (V := ASDAdjoint.Fiber E) i with
      | none =>
          have hp : patches i = ∅ := by simp [patches,CountableChartCover.patches,hc]
          simp [hp]
      | some a =>
          let e := extChartAt (𝓡 4) a
          let W := AdjointTensorChartReadout.chartDomain E J a
          let V := W ∩ e.symm ⁻¹' U
          have hW : IsOpen W := AdjointTensorLocalOperator.chartDomain_isOpen E J a
          have hSym : ContinuousOn e.symm W :=
            (continuousOn_extChartAt_symm a).mono (fun _ hz => hz.1)
          obtain ⟨O,hO,hEq⟩ := (continuousOn_iff'.mp hSym) U hU
          have hV : IsOpen V := by
            change IsOpen (W ∩ e.symm ⁻¹' U)
            rw [inter_comm,hEq]
            exact hO.inter hW
          have hPatchEq : patches i = e.source ∩ e ⁻¹' W := by
            simp only [patches,CountableChartCover.patches,hc]
            rw [AdjointTensorPhysicalChartGreen.chart_domain_preimage,extChartAt_source]
            rfl
          have hDomain : e.source ∩ e ⁻¹' V = patches i ∩ U := by
            rw [hPatchEq]
            ext q
            constructor
            · rintro ⟨hq,hv,hqu⟩
              have hu : e.symm (e q) ∈ U := hqu
              exact ⟨⟨hq,hv⟩, (e.left_inv hq) ▸ hu⟩
            · rintro ⟨⟨hq,hv⟩,hqu⟩
              refine ⟨hq,hv,?_⟩
              change e.symm (e q) ∈ U
              rw [e.left_inv hq]
              exact hqu
          have hSub : e.source ∩ e ⁻¹' V ⊆ U := hDomain.symm ▸ inter_subset_right
          have hZeroSmall : ∀ᵐ q ∂μp.restrict (e.source ∩ e ⁻¹' V), xn.val.ofLp 0 q = 0 :=
            hx.filter_mono (ae_mono (Measure.restrict_mono_set _ hSub))
          have hJ := zero_jet_on_the_same_smaller_chart S hGeom k a V hV inter_subset_left xn
            hZeroSmall j
          rw [← hDomain]
          exact hJ
    have hUnion := (ae_restrict_iUnion_iff (fun i => patches i ∩ U)
      (fun q => x.val.ofLp j q = 0)).2 hPatch
    rw [hCover] at hUnion
    exact hUnion
  run_tac liftM (recordBoundary "ACTUAL_COUNTABLE_PREFERRED_COVER_INTERSECTED_WITH_THE_GIVEN_OPEN_SET")
  refine ⟨?_,?_⟩
  · intro U hU x y hxy j
    let z : X := x - y
    have hRead (i : Fin (k + 1)) :
        (fun q : P => z.val.ofLp i q) =ᵐ[μp.restrict U]
          fun q => x.val.ofLp i q - y.val.ofLp i q :=
      ae_restrict_of_ae (Lp.coeFn_sub (x.val.ofLp i) (y.val.ofLp i))
    have hz : ∀ᵐ q ∂μp.restrict U, z.val.ofLp 0 q = 0 := by
      filter_upwards [hxy,hRead 0] with q hq hr
      exact hr.trans (sub_eq_zero.mpr hq)
    filter_upwards [hAllZero U hU z hz j,hRead j] with q hq hr
    exact sub_eq_zero.mp (hr.symm.trans hq)
  · intro A hA x hZero j
    have hU : IsOpen Aᶜ := hA.isOpen_compl
    exact (ae_restrict_iff' hU.measurableSet).mp
      (hAllZero Aᶜ hU x ((ae_restrict_iff' hU.measurableSet).mpr hZero) j)

run_cmd recordBoundary "OPEN_LOCALITY_AND_CLOSED_SUPPORT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
