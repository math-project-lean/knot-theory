import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 24000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1160:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f4e6af344787_B1160_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private abbrev Coefficients :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

private def zeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
  toFun i := (Fin.elim0, i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v, i⟩
    apply Prod.ext
    · funext j
      exact Fin.elim0 j
    · rfl

private def zeroCoordinateIsometry :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] Coefficients :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ zeroIndex

private theorem norm_singleton_product {V : Fin 1 → Type*}
    [∀ i, NormedAddCommGroup (V i)] (x : PiLp 2 V) : ‖x 0‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]

run_cmd recordBoundary "EXACT_ZERO_COORDINATE_AND_SINGLETON_NORM_CHECKED"

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_compact_chart_test
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a : ASDGeometry.Complement G) (ψ : Model 4 → ASDAdjoint.AdjointModel),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ AdjointTensorChartReadout.chartDomain E J a →
      let e := extChartAt (𝓡 4) a;
      let ta := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a;
      let U := e.source ∩ e ⁻¹' (AdjointTensorChartReadout.chartDomain E J a);
      ∃ T : ASDAdjoint.CovariantTensor E 0,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        (∀ q ∈ U, ∀ v, T q v = ta.symmL ℝ q (ψ (e q))) ∧
        ∀ q ∉ U, ∀ v, T q v = 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro a ψ hψ hComp hSupp e ta U
  classical
  let O := AdjointTensorChartReadout.chartDomain E J a
  let P := ASDGeometry.Complement G
  let ad := ASDAdjoint.AdjointModel
  let Adj := ASDAdjoint.Fiber E
  have hUValue : U = e.source ∩ ta.baseSet :=
    AdjointTensorPhysicalChartGreen.chart_domain_preimage E J a
  have hU : IsOpen U := by
    rw [hUValue]
    exact (isOpen_extChartAt_source a).inter ta.open_baseSet
  have hBase (q : P) (hq : q ∈ U) : q ∈ ta.baseSet := (hUValue ▸ hq).2
  let s (q : P) : Adj q := if q ∈ U then ta.symmL ℝ q (ψ (e q)) else 0
  let S := e.symm '' tsupport ψ
  have hS : IsCompact S :=
    hComp.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono (fun z hz => (hSupp hz).1))
  have hSU : S ⊆ U := by
    rintro q ⟨z, hz, rfl⟩
    have hzO : z ∈ O := hSupp hz
    refine ⟨e.map_target hzO.1, ?_⟩
    change e (e.symm z) ∈ O
    rw [e.right_inv hzO.1]
    exact hzO
  have hZero (q : P) (hq : q ∉ S) : s q = 0 := by
    by_cases hu : q ∈ U
    · have hne : e q ∉ tsupport ψ := fun hz => hq ⟨e q, hz, e.left_inv hu.1⟩
      simp [s, hu, image_eq_zero_of_notMem_tsupport hne]
    · simp [s, hu]
  have hSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
      (fun q : P => (⟨q, s q⟩ : TotalSpace ad Adj)) := by
    intro q
    by_cases hq : q ∈ U
    · have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ e q :=
        contMDiffAt_extChartAt' (n := ∞) (by
          simpa only [e, extChartAt_source] using hq.1)
      have hψAt := hψ.contMDiff.contMDiffAt.comp q he
      have hTarget : (q, ψ (e q)) ∈ ta.target := ta.mem_target.mpr (hBase q hq)
      have ht := ((ta.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)) _ hTarget).contMDiffAt
        (ta.open_target.mem_nhds hTarget)
      apply (ht.comp q (contMDiffAt_id.prodMk hψAt)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hq] with p hp
      change (⟨p, s p⟩ : TotalSpace ad Adj) = ta.toOpenPartialHomeomorph.symm (p, ψ (e p))
      rw [show s p = ta.symmL ℝ p (ψ (e p)) by simp [s, hp], ta.symmL_apply (hBase p hp)]
      exact ta.mk_symm (hBase p hp) _
    · apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ad) (E := Adj) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds (fun h => hq (hSU h))] with p hp
      simp [hZero p hp, Bundle.zeroSection]
  let T : ASDAdjoint.CovariantTensor E 0 := fun q =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (s q)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro c i
    let ec := extChartAt (𝓡 4) c
    let tc := trivializationAt ad Adj c
    have hr : ContMDiffOn (𝓡 4) 𝓘(ℝ, ad) ∞
        (fun q : P => (tc (⟨q, s q⟩ : TotalSpace ad Adj)).2) tc.baseSet :=
      (contMDiffOn_snd (s := Set.univ)).comp
        ((tc.contMDiffOn (IB := 𝓡 4) (n := ∞)).comp hSmooth.contMDiffOn
          (fun q hq => tc.mem_source.mpr hq)) (fun _ _ => Set.mem_univ _)
    have hf := hr.comp ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) c).mono
      (inter_subset_left : ec.target ∩ ec.symm ⁻¹' tc.baseSet ⊆ ec.target)) (fun _ hz => hz.2)
    exact hf.contDiffOn
  · intro q hq v
    change s q = _
    simp [s, hq]
  · intro q hq v
    change s q = 0
    simp [s, hq]

run_cmd recordBoundary "SMOOTH_COMPACT_TESTS_IN_FIXED_ACTUAL_ADJOINT_CHART_CHECKED"

set_option backward.isDefEq.respectTransparency false in
private theorem compact_adjoint_test_memLp (O : Set (Model 4)) (ρ : Model 4 → ℝ)
    (hO : IsOpen O) (hρ : ContinuousOn ρ O)
    (ψ : Model 4 → ASDAdjoint.AdjointModel)
    (hψ : ContDiff ℝ ∞ ψ) (hComp : HasCompactSupport ψ) (hSupp : tsupport ψ ⊆ O) :
    MemLp ψ 2 (LocalWeightedMatrixIBP.localWeightedVolume O ρ) := by
  let ξ := LocalWeightedMatrixIBP.localWeightedVolume O ρ
  have hFinite : ξ (tsupport ψ) < ⊤ :=
    LocalWeightedLpTests.compact_localWeightedVolume_lt_top O ρ hO hρ _ hComp hSupp
  let : IsFiniteMeasure (ξ.restrict (tsupport ψ)) := isFiniteMeasure_restrict.mpr hFinite.ne
  have hMem : MemLp ψ 2 (ξ.restrict (tsupport ψ)) :=
    hψ.continuous.memLp_of_hasCompactSupport hComp
  have hi : (tsupport ψ).indicator ψ = ψ := by
    funext z
    by_cases hz : z ∈ tsupport ψ
    · simp [hz]
    · simp [hz, image_eq_zero_of_notMem_tsupport hz]
  change MemLp ψ 2 ξ
  rw [← hi, memLp_indicator_iff_restrict (isClosed_tsupport ψ).measurableSet]
  exact hMem

-- Use the exact audited weighted test separation from the pinned B1002 module.
elab "actualB1002% " key:str : term => do
  let root := Lean.Name.num
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

set_option backward.isDefEq.respectTransparency false in
/-- The actual scalar order-zero completion reads precisely the entire original
physical L² coefficient space. -/
theorem the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target :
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
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let mu := S.measure;
  let W := ASDDomains.Sobolev E J S.atlas g mu Aref Dref 0 0;
  let zeroRead := ASDDomains.zeroJet E J S.atlas g mu Aref Dref 0 0;
  Function.Bijective zeroRead ∧
    (∀ u : W, ‖zeroRead u‖ = ‖u.val‖) ∧
    ∀ (f : MeasureTheory.Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 mu),
      ∃! u : W, zeroRead u = f := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hGeom Adj Tan AdjMap TanMap hAdj hTan μ W zeroRead
  classical
  let : BorelSpace P := ⟨rfl⟩
  let H := Lp Coefficients 2 μ
  let β : Fin 1 → Type := fun j => ↥(Lp (CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
  let X := ASDDomains.JetSpace μ 0 0
  let p₀ : X →L[ℝ] H := by
    change PiLp 2 β →L[ℝ] β (0 : Fin 1)
    exact PiLp.proj (𝕜 := ℝ) 2 β (0 : Fin 1)
  have hNorm (x : X) : ‖p₀ x‖ = ‖x‖ := norm_singleton_product x
  have hNormW (u : W) : ‖zeroRead u‖ = ‖u.val‖ := hNorm u.val
  have hInj : Function.Injective zeroRead := by
    intro u v huv
    apply Subtype.ext
    apply PiLp.ext
    intro j
    rw [Fin.eq_zero j]
    exact huv
  let M := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 0
  let R := M.map p₀.toLinearMap
  have hMValue : (M : Set X) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0 :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 0 0
  have hRValue : (R : Set H) = Set.range zeroRead := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hMValue ▸ hx⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, hMValue.symm ▸ u.property, rfl⟩
  have hMClosed : IsClosed (M : Set X) := by
    rw [hMValue]
    exact isClosed_closure
  let : IsClosed (M : Set X) := hMClosed
  have hIso : Isometry (fun x : M => p₀ x.val) := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (p₀ x.val) (p₀ y.val) = dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hNorm]
  have hRClosed : IsClosed (R : Set H) := by
    have hRange : (R : Set H) = Set.range (fun x : M => p₀ x.val) := by
      ext z
      exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ => ⟨x.val, x.property, he⟩⟩
    rw [hRange]
    exact hIso.isUniformInducing.isComplete_range.isClosed
  let : IsClosed (R : Set H) := hRClosed
  let : MeasurableSpace ad := borel ad
  let : BorelSpace ad := ⟨rfl⟩
  let : MeasurableSpace AdjMap := borel AdjMap
  let : BorelSpace AdjMap := ⟨rfl⟩
  let : MeasurableSpace Coefficients := borel Coefficients
  let : BorelSpace Coefficients := ⟨rfl⟩
  let : MeasurableSpace (ad →L[ℝ] Coefficients) := borel _
  let : BorelSpace (ad →L[ℝ] Coefficients) := ⟨rfl⟩
  let modelRead := originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension b
  let c₀ (T : ASDAdjoint.CovariantTensor E 0) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0
  have hReadZero (T : ASDAdjoint.CovariantTensor E 0) (q : P) (z : Adj q)
      (hz : ∀ v, T q v = z) :
      c₀ T q = zeroCoordinateIsometry (CFCMetricReadout.originalFiberIsometry ad q b z) := by
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q (T q _) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q z i.2
    rw [one_mul, hz]
  have hOrthogonal (f : H) (hf : f ∈ Rᗮ) : f = 0 := by
    have hLocal (a : P) :
        ∀ᵐ q ∂(μ.restrict ((extChartAt (𝓡 4) a).source ∩
          (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a))),
          f q = 0 := by
      let e := extChartAt (𝓡 4) a
      let ta := trivializationAt ad Adj a
      let O := AdjointTensorChartReadout.chartDomain E J a
      let ρ := AdjointCoordinateDensity.density G g a
      let ξ := LocalWeightedMatrixIBP.localWeightedVolume O ρ
      let U := e.source ∩ e ⁻¹' O
      let η := μ.restrict U
      have hO : IsOpen O := AdjointTensorLocalOperator.chartDomain_isOpen E J a
      have hSub : O ⊆ e.target := fun _ hz => hz.1
      have hUValue : U = e.source ∩ ta.baseSet :=
        AdjointTensorPhysicalChartGreen.chart_domain_preimage E J a
      have hU : IsOpen U := by
        rw [hUValue]
        exact (isOpen_extChartAt_source a).inter ta.open_baseSet
      have hBase (q : P) (hq : q ∈ U) : q ∈ ta.baseSet := (hUValue ▸ hq).2
      have hρ : ContinuousOn ρ O := ((AdjointCoordinateDensity.density_contDiffOn g a).mono hSub).continuousOn
      have he : AEMeasurable e η :=
        (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_set inter_subset_left
      have hMap : Measure.map e η = ξ :=
        MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hGeom.volume O hO hSub
      have hInv : AEMeasurable e.symm ξ :=
        (((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hSub).aemeasurable hO.measurableSet).mono_ac
          (withDensity_absolutelyContinuous (volume.restrict O) _)
      have hUE : ∀ᵐ q ∂η, q ∈ U := ae_restrict_mem hU.measurableSet
      have hOE : ∀ᵐ z ∂ξ, z ∈ O :=
        (withDensity_absolutelyContinuous (volume.restrict O) _).ae_le (ae_restrict_mem hO.measurableSet)
      have hInvMap : Measure.map e.symm ξ = η := by
        have hev : AEMeasurable e.symm (Measure.map e η) := hMap.symm ▸ hInv
        rw [← hMap, AEMeasurable.map_map_of_aemeasurable hev he]
        have hLeft : e.symm ∘ e =ᵐ[η] id := by
          filter_upwards [hUE] with q hq
          exact e.left_inv hq.1
        rw [Measure.map_congr hLeft, Measure.map_id]
      let fixedRead : ad →L[ℝ] Coefficients :=
        zeroCoordinateIsometry.toLinearIsometry.toContinuousLinearMap.comp modelRead.toContinuousLinearMap
      let L (q : P) : ad →L[ℝ] Coefficients :=
        fixedRead.comp (((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp (ta.symmL ℝ q))
      have hL : Measurable L :=
        (ContinuousLinearMap.compL ℝ ad ad Coefficients fixedRead).continuous.measurable.comp (hAdj a)
      have hAction (q : P) (v : ad) :
          L q v = zeroCoordinateIsometry
            (CFCMetricReadout.originalFiberIsometry ad q b (ta.symmL ℝ q v)) := by
        change zeroCoordinateIsometry (modelRead
          ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q (ta.symmL ℝ q v))) = _
        have hfRead :
            (trivializationAt ad Adj q).continuousLinearMapAt ℝ q (ta.symmL ℝ q v) =
              CovariantSobolev.fiberCoordinates ad q (ta.symmL ℝ q v) :=
          (congrFun ((trivializationAt ad Adj q).coe_continuousLinearEquivAt_eq
            (R := ℝ) (mem_baseSet_trivializationAt ad Adj q)) (ta.symmL ℝ q v)).symm
        rw [hfRead, original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC
          E J ASDDomains.coefficientDimension b q]
      have hLNorm (q : P) (hq : q ∈ U) (v : ad) : ‖L q v‖ = ‖v‖ := by
        rw [hAction, zeroCoordinateIsometry.norm_map,
          (CFCMetricReadout.originalFiberIsometry ad q b).norm_map]
        have hn := original_actual_native_adjoint_trivialization_preserves_original_fiber_norm
          E J a q (hBase q hq) (ta.symmL ℝ q v)
        have hh := congrFun (ta.coe_continuousLinearEquivAt_eq (R := ℝ) (hBase q hq)) (ta.symmL ℝ q v)
        rw [ta.continuousLinearMapAt_symmL (hBase q hq)] at hh
        exact hn.symm.trans (congrArg norm hh)
      have hLSurj (q : P) (hq : q ∈ U) : Function.Surjective (L q) := by
        intro y
        let tq := trivializationAt ad Adj q
        let p := tq.continuousLinearEquivAt ℝ q (mem_baseSet_trivializationAt ad Adj q)
        let z := p.symm (modelRead.symm (zeroCoordinateIsometry.symm y))
        refine ⟨ta.continuousLinearMapAt ℝ q z, ?_⟩
        change zeroCoordinateIsometry (modelRead
          (tq.continuousLinearMapAt ℝ q (ta.symmL ℝ q (ta.continuousLinearMapAt ℝ q z)))) = y
        rw [ta.symmL_continuousLinearMapAt (hBase q hq)]
        have hp : tq.continuousLinearMapAt ℝ q z = p z :=
          (congrFun (tq.coe_continuousLinearEquivAt_eq (R := ℝ)
            (mem_baseSet_trivializationAt ad Adj q)) z).symm
        rw [hp]
        change zeroCoordinateIsometry (modelRead
          (p (p.symm (modelRead.symm (zeroCoordinateIsometry.symm y))))) = y
        rw [p.apply_symm_apply, modelRead.apply_symm_apply, zeroCoordinateIsometry.apply_symm_apply]
      let F (z : Model 4) : ad := (L (e.symm z)).adjoint (f (e.symm z))
      have hfPull : MemLp (fun z => f (e.symm z)) 2 ξ := by
        have h : MemLp (fun q => f q) 2 η := (Lp.memLp f).restrict U
        rw [← hInvMap] at h
        exact h.comp_of_map hInv
      have hAdjoint :
          AEStronglyMeasurable (fun z => (L (e.symm z)).adjoint) ξ :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ad) (F := Coefficients)).continuous.comp_aestronglyMeasurable
          (hL.comp_aemeasurable hInv).aestronglyMeasurable
      have hFMeas : AEStronglyMeasurable F ξ :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Coefficients) (F := ad)).continuous.comp_aestronglyMeasurable
          (hAdjoint.prodMk hfPull.aestronglyMeasurable)
      have hF : MemLp F 2 ξ := by
        apply hfPull.norm.mono' hFMeas
        filter_upwards [hOE] with z hz
        have hq : e.symm z ∈ U := by
          refine ⟨e.map_target (hSub hz), ?_⟩
          change e (e.symm z) ∈ O
          rw [e.right_inv (hSub hz)]
          exact hz
        have hBound : ‖L (e.symm z)‖ ≤ 1 :=
          (L (e.symm z)).opNorm_le_bound zero_le_one (fun v => by rw [hLNorm _ hq, one_mul])
        have hAdjBound : ‖(L (e.symm z)).adjoint‖ ≤ 1 := by
          rw [(ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map]
          exact hBound
        simpa only [one_mul] using
          (L (e.symm z)).adjoint.le_of_opNorm_le hAdjBound (f (e.symm z))
      have hFZero : ∀ᵐ z ∂ξ, F z = 0 := by
        change F =ᵐ[ξ] fun _ => (0 : ad)
        apply (actualB1002% "local_pairing_uniqueness") O ρ hO hρ F (fun _ => 0) hF continuousOn_const
        intro ψ hψ hComp hSupp
        simp only [inner_zero_left, integral_zero]
        obtain ⟨T, hT, hTin, hTout⟩ := smooth_compact_chart_test E J a ψ hψ hComp hSupp
        have hMeas : Measurable (c₀ T) :=
          OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
            S hAdj hTan 0 T hT (fun _ => 1) measurable_const 0
        have hTinRead (q : P) (hq : q ∈ U) : c₀ T q = L q (ψ (e q)) :=
          (hReadZero T q _ (hTin q hq)).trans (hAction q _).symm
        have hToutRead (q : P) (hq : q ∉ U) : c₀ T q = 0 := by
          rw [hReadZero T q 0 (hTout q hq), map_zero, map_zero]
        have hL2 : MemLp (c₀ T) 2 μ := by
          have hm : MemLp ψ 2 ξ := compact_adjoint_test_memLp O ρ hO hρ ψ hψ hComp hSupp
          rw [← hMap] at hm
          have hCompL := hm.comp_of_map he
          have hRestr : MemLp (c₀ T) 2 η := by
            apply hCompL.congr_norm hMeas.aestronglyMeasurable
            filter_upwards [hUE] with q hq
            rw [Function.comp_apply, hTinRead q hq, hLNorm q hq]
          have hInd : U.indicator (c₀ T) = c₀ T := by
            funext q
            by_cases hq : q ∈ U
            · exact Set.indicator_of_mem hq _
            · rw [Set.indicator_of_notMem hq, hToutRead q hq]
          simpa only [hInd] using (memLp_indicator_iff_restrict hU.measurableSet).2 hRestr
        obtain ⟨u, _, _, _, hu, _⟩ :=
          OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget.the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure
            S T hT hL2
        have hInRange : hL2.toLp (c₀ T) ∈ R := by
          change hL2.toLp (c₀ T) ∈ (R : Set H)
          rw [hRValue]
          exact ⟨u, hu⟩
        have hPair : inner ℝ f (hL2.toLp (c₀ T)) = 0 := (R.mem_orthogonal' f).1 hf _ hInRange
        have hFull : (∫ q, inner ℝ (f q) (c₀ T q) ∂μ) = 0 := by
          rw [MeasureTheory.L2.inner_def] at hPair
          calc
            _ = ∫ q, inner ℝ (f q) ((hL2.toLp (c₀ T)) q) ∂μ := by
              apply integral_congr_ae
              filter_upwards [hL2.coeFn_toLp] with q hq
              rw [hq]
            _ = 0 := hPair
        have hRestrict : (∫ q, inner ℝ (f q) (c₀ T q) ∂η) = 0 := by
          have hInd : U.indicator (fun q => inner ℝ (f q) (c₀ T q)) =
              (fun q => inner ℝ (f q) (c₀ T q)) := by
            funext q
            by_cases hq : q ∈ U
            · exact Set.indicator_of_mem hq _
            · rw [Set.indicator_of_notMem hq, hToutRead q hq, inner_zero_right]
          rw [← integral_indicator hU.measurableSet, hInd]
          exact hFull
        have hInnerMeas : AEStronglyMeasurable (fun z => inner ℝ (F z) (ψ z)) ξ :=
          hFMeas.inner hψ.continuous.aestronglyMeasurable
        change (∫ z, inner ℝ (F z) (ψ z) ∂ξ) = 0
        rw [← hMap] at hInnerMeas ⊢
        rw [integral_map he hInnerMeas]
        calc
          _ = ∫ q, inner ℝ (f q) (c₀ T q) ∂η := by
            apply integral_congr_ae
            filter_upwards [hUE] with q hq
            change inner ℝ ((L (e.symm (e q))).adjoint (f (e.symm (e q)))) (ψ (e q)) =
              inner ℝ (f q) (c₀ T q)
            rw [e.left_inv hq.1, ContinuousLinearMap.adjoint_inner_left, hTinRead q hq]
          _ = 0 := hRestrict
      have hPullZero : ∀ᵐ q ∂η, F (e q) = 0 := by
        apply ae_of_ae_map he (p := fun z => F z = 0)
        rwa [hMap]
      filter_upwards [hUE, hPullZero] with q hq hz
      have hh : (L q).adjoint (f q) = 0 := by
        change (L (e.symm (e q))).adjoint (f (e.symm (e q))) = 0 at hz
        rw [e.left_inv hq.1] at hz
        exact hz
      obtain ⟨v, hv⟩ := hLSurj q hq (f q)
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      calc
        inner ℝ (f q) (f q) = inner ℝ (f q) (L q v) := congrArg (inner ℝ (f q)) hv.symm
        _ = inner ℝ ((L q).adjoint (f q)) v := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = 0 := by rw [hh, inner_zero_left]
    let U := CountableChartCover.patches (H := Model 4) (F := ad) (V := Adj)
    have hCover : (⋃ i, U i) = Set.univ := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact CountableChartCover.patches_cover q
    have hPatch (i : ℕ) : ∀ᵐ q ∂(μ.restrict (U i)), f q = 0 := by
      cases hc : CountableChartCover.centers (H := Model 4) (F := ad) (V := Adj) i with
      | none => simp [U, CountableChartCover.patches, hc]
      | some a =>
        have hp : U i = (extChartAt (𝓡 4) a).source ∩
            (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a) := by
          simp only [U, CountableChartCover.patches, hc]
          rw [AdjointTensorPhysicalChartGreen.chart_domain_preimage, extChartAt_source]
          rfl
        rw [hp]
        exact hLocal a
    have hAll := (ae_restrict_iUnion_iff U (fun q => f q = 0)).2 hPatch
    have hFull : ∀ᵐ q ∂μ, f q = 0 := by simpa only [hCover, Measure.restrict_univ] using hAll
    apply Lp.ext
    filter_upwards [hFull, Lp.coeFn_zero Coefficients 2 μ] with q hq hz
    exact hq.trans hz.symm
  have hOrth : Rᗮ = ⊥ := (Submodule.eq_bot_iff _).2 hOrthogonal
  have hTop : R = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hOrth
  have hSurj : Function.Surjective zeroRead := by
    intro f
    have hf : f ∈ R := by rw [hTop]; exact Submodule.mem_top
    change f ∈ Set.range zeroRead
    rwa [← hRValue]
  refine ⟨⟨hInj, hSurj⟩, hNormW, ?_⟩
  intro f
  obtain ⟨u, hu⟩ := hSurj f
  exact ⟨u, hu, fun v hv => hInj (hv.trans hu.symm)⟩

run_cmd recordBoundary "ACTUAL_ORDER_ZERO_FULL_RANGE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
