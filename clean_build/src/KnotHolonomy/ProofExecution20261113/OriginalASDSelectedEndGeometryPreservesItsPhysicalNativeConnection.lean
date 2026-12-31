import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
import KnotHolonomy.ProofExecution20261113.SameSmoothBundleAtlasBorelPreferredFrames
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets

noncomputable section
open Set Function Filter Bundle Module MeasureTheory _root_.Topology Manifold KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013 ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1532:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "BEGIN"


private theorem atlas_identity_smooth
    {X H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ X H) (src dst : ChartedSpace H M)
    (hSrc : letI := src; IsManifold I ∞ M)
    (hDst : letI := dst; IsManifold I ∞ M)
    (hAtlas : src.atlas = dst.atlas) :
    @ContMDiff ℝ _ X _ _ H _ I M _ src X _ _ H _ I M _ dst ∞ id := by
  intro x
  let e := @chartAt H _ M _ src x
  have hx : x ∈ e.source := by
    let _ := src
    exact mem_chart_source H x
  have hs : letI := src; e ∈ IsManifold.maximalAtlas I ∞ M := by
    let _ := src
    let _ := hSrc
    exact IsManifold.chart_mem_maximalAtlas x
  have hd : letI := dst; e ∈ IsManifold.maximalAtlas I ∞ M := by
    let _ := dst
    let _ := hDst
    apply IsManifold.subset_maximalAtlas
    change e ∈ dst.atlas
    rw [← hAtlas]
    let _ := src
    exact chart_mem_atlas H x
  refine (@contMDiffAt_iff_of_mem_maximalAtlas ℝ _ X _ _ H _ I M _ src
    X _ _ H _ I M _ dst (e := e) (e' := e) (n := ∞) (f := id) (x := x)
    hs hd hx hx).mpr ⟨continuousAt_id, ?_⟩
  apply (contDiffWithinAt_id (𝕜 := ℝ) (n := ∞)).congr_of_eventuallyEq
  · filter_upwards [e.extend_target_mem_nhdsWithin (I := I) hx] with y hy
    exact (e.extend I).right_inv hy
  · exact (e.extend I).right_inv ((e.extend I).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hx))

private theorem total_atlas_eq
    {P F H : Type*} [TopologicalSpace P] [TopologicalSpace F] [TopologicalSpace H]
    {V : P → Type*} [∀ q, TopologicalSpace (V q)] [TopologicalSpace (TotalSpace F V)]
    [ChartedSpace H P] (new old : FiberBundle F V)
    (h : new.trivializationAtlas' = old.trivializationAtlas') :
    (letI := new; (FiberBundle.chartedSpace (HB := H) (E := V) (F := F)).atlas) =
      (letI := old; (FiberBundle.chartedSpace (HB := H) (E := V) (F := F)).atlas) := by
  exact congrArg
    (fun s => Set.image2 OpenPartialHomeomorph.trans
      ((fun e : Trivialization F (π F V) => e.toOpenPartialHomeomorph) '' s)
      (atlas (ModelProd H F) (P × F))) h

private theorem smooth_section_comp_atlas_identity
    {X H P Y L M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace H P] (I : ModelWithCorners ℝ X H) (I' : ModelWithCorners ℝ Y L)
    (src dst : ChartedSpace L M) (sectionMap : P → M)
    (hId : @ContMDiff ℝ _ Y _ _ L _ I' M _ src Y _ _ L _ I' M _ dst ∞ id)
    (hs : @ContMDiff ℝ _ X _ _ H _ I P _ inferInstance Y _ _ L _ I' M _ src ∞ sectionMap) :
    @ContMDiff ℝ _ X _ _ H _ I P _ inferInstance Y _ _ L _ I' M _ dst ∞ sectionMap :=
  @ContMDiff.comp ℝ _ X _ _ H _ I P _ Y _ _ L _ I' M _
    Y _ _ L _ I' M _ inferInstance src dst (f := sectionMap) (g := id) (n := ∞) hId hs


private theorem smooth_evaluation_comp_atlas_identity
    {X H P Y L M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace H P] (I : ModelWithCorners ℝ X H) (I' : ModelWithCorners ℝ Y L)
    (src dst : ChartedSpace L M) (evaluation : P → M) {U : Set P}
    (hId : @ContMDiff ℝ _ Y _ _ L _ I' M _ src Y _ _ L _ I' M _ dst ∞ id)
    (hs : @ContMDiffOn ℝ _ X _ _ H _ I P _ inferInstance Y _ _ L _ I' M _ src ∞ evaluation U) :
    @ContMDiffOn ℝ _ X _ _ H _ I P _ inferInstance Y _ _ L _ I' M _ dst ∞ evaluation U :=
  @ContMDiff.comp_contMDiffOn ℝ _ X _ _ H _ I P _ Y _ _ L _ I' M _
    Y _ _ L _ I' M _ inferInstance src dst (f := evaluation) (g := id) (n := ∞) (s := U) hId hs

private theorem inclusion_comp_atlas_identity
    {X H M Y K N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace K] {topN : TopologicalSpace N}
    (I : ModelWithCorners ℝ X H) (I' : ModelWithCorners ℝ Y K)
    (src dst : ChartedSpace H M) {chartN : @ChartedSpace K _ N topN} (f : M → N)
    (hf : @ContMDiff ℝ _ X _ _ H _ I M _ dst Y _ _ K _ I' N topN chartN ∞ f)
    (hId : @ContMDiff ℝ _ X _ _ H _ I M _ src X _ _ H _ I M _ dst ∞ id) :
    @ContMDiff ℝ _ X _ _ H _ I M _ src Y _ _ K _ I' N topN chartN ∞ f :=
  @ContMDiff.comp ℝ _ X _ _ H _ I M _ X _ _ H _ I M _
    Y _ _ K _ I' N topN src dst chartN (f := id) (g := f) (n := ∞) hf hId

open KnotHolonomy.FullContracts20261013.ASDSectors in
open scoped Bundle in
private theorem originalFiberSmooth :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G),
      let _ := G.ambientCharts; letI := G.ambientManifold
      ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

private theorem smooth_test_section_at
    {P X H F : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace H] [ChartedSpace H P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [fb : FiberBundle F V] [vb : VectorBundle ℝ F V]
    (I : ModelWithCorners ℝ X H) [IsManifold I ∞ P] [sb : ContMDiffVectorBundle ∞ F V I]
    (q : P) (w : V q) :
    ∃ σ : ∀ x, V x,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => (⟨x, σ x⟩ : TotalSpace F V)) ∧ σ q = w := by
  let e := trivializationAt F V q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt F V q
  let z := e.continuousLinearMapAt ℝ q w
  let s (x : P) : V x := e.symmL ℝ x z
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun x => (⟨x, s x⟩ : TotalSpace F V)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff (IB := I)).mpr
    refine (contMDiffOn_const (c := z)).congr fun x hx => ?_
    change (e ⟨x, e.symmL ℝ x z⟩).2 = z
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
    exact e.continuousLinearMapAt_symmL hx z
  have hsq : s q = w := e.symmL_continuousLinearMapAt hq w
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) q).mem_iff.mp
    (e.open_baseSet.mem_nhds hq)
  let σ (x : P) : V x := χ x • s x
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hsx := (hs x (hχ hx)).contMDiffAt (e.open_baseSet.mem_nhds (hχ hx))
      exact χ.contMDiffAt.smul_section hsx
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hnot : y ∉ Function.support χ := fun h => hy (subset_closure h)
        simpa only [Function.mem_support, not_not] using hnot
      apply (Bundle.contMDiffAt_zeroSection (IB := I) (F := F) (E := V) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [σ, hy, zero_smul, Bundle.zeroSection]
  · change χ q • s q = w
    rw [χ.eq_one, one_smul, hsq]

open scoped Bundle in
private theorem smooth_original_test_at {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : ASDSectors.FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (w : E.Fiber q) :
    ∃ σ : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E σ ∧ σ q = w := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.realVectorBundle
  let _ : ∀ x : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber x) :=
    fun x => ASDSectors.FramedSU2Bundle.normedFiber E x
  let _ : ∀ x : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber x) :=
    fun x => ASDSectors.FramedSU2Bundle.realNormedFiber E x
  exact smooth_test_section_at (F := ASDSectors.SU2Model) (V := E.Fiber)
    (fb := ASDSectors.FramedSU2Bundle.fiberBundle E)
    (vb := ASDSectors.FramedSU2Bundle.realVectorBundle E)
    (sb := originalFiberSmooth E) (𝓡 4) q w




/-- The identity across two preferred-chart assignments in one smooth atlas. -/
private theorem bundle_atlas_identity
    {P X H F : Type*} [TopologicalSpace P] [TopologicalSpace H] [ChartedSpace H P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)]
    (I : ModelWithCorners ℝ X H) [IsManifold I ∞ P]
    (src dst : FiberBundle F V)
    (vSrc : letI := src; VectorBundle ℝ F V)
    (vDst : letI := dst; VectorBundle ℝ F V)
    (sSrc : letI := src; letI := vSrc; ContMDiffVectorBundle ∞ F V I)
    (sDst : letI := dst; letI := vDst; ContMDiffVectorBundle ∞ F V I)
    (hAtlas : src.trivializationAtlas' = dst.trivializationAtlas') :
    let cSrc := letI := src; (FiberBundle.chartedSpace (HB := H) (E := V) (F := F))
    let cDst := letI := dst; (FiberBundle.chartedSpace (HB := H) (E := V) (F := F))
    let IProd := I.prod 𝓘(ℝ, F)
    @ContMDiff ℝ _ _ _ _ _ _ IProd _ _ cSrc _ _ _ _ _ IProd _ _ cDst ∞ id := by
  let IProd := I.prod 𝓘(ℝ, F)
  let cSrc : ChartedSpace (ModelProd H F) (TotalSpace F V) :=
    letI := src
    FiberBundle.chartedSpace
  let cDst : ChartedSpace (ModelProd H F) (TotalSpace F V) :=
    letI := dst
    FiberBundle.chartedSpace
  have hs : letI := cSrc; IsManifold IProd ∞ (TotalSpace F V) := by
    let _ := src
    let _ := vSrc
    let _ := sSrc
    exact Bundle.TotalSpace.isManifold (IB := I) (n := ∞) F V
  have hd : letI := cDst; IsManifold IProd ∞ (TotalSpace F V) := by
    let _ := dst
    let _ := vDst
    let _ := sDst
    exact Bundle.TotalSpace.isManifold (IB := I) (n := ∞) F V
  exact atlas_identity_smooth IProd cSrc cDst hs hd (total_atlas_eq src dst hAtlas)

run_cmd recordBoundary "SAME_TOTAL_ATLAS"


private theorem same_native_end_on_smooth_domain
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (src dst : ASDWeightedGauge.EndGeometry E)
    (A : E.NativeConnection)
    (Dsrc : ASDWeightedGauge.NativeEndConnection E src A)
    (Ddst : ASDWeightedGauge.NativeEndConnection E dst A)
    (T : ASDWeightedGauge.EndSection E)
    (hs : ASDWeightedGauge.SmoothEndSection E src T)
    (hd : ASDWeightedGauge.SmoothEndSection E dst T) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      (letI := src.fiberBundle; letI := src.vectorBundle; letI := src.smoothBundle; Dsrc.val T q v) =
      (letI := dst.fiberBundle; letI := dst.vectorBundle; letI := dst.smoothBundle; Ddst.val T q v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q v
  change ASDAdjoint.FrobeniusEnd.toEnd _ (Dsrc.val T q v) =
    ASDAdjoint.FrobeniusEnd.toEnd _ (Ddst.val T q v)
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨σ, hσ, hσq⟩ := smooth_original_test_at E q w
  rw [← hσq]
  exact (Dsrc.property.2 T σ hs hσ q v).trans (Ddst.property.2 T σ hd hσ q v).symm

run_cmd recordBoundary "SAME_PHYSICAL_NATIVE_DERIVATIVE"


-- Record the unitary-frame construction as part of the resident proof trace.
set_option linter.unusedTactic false in
theorem the_same_original_end_bundle_admits_borel_preferred_coordinates_and_preserves_its_smooth_native_connection :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := G.ambientSecondCountable;
  let E := S.bundle;
  let Aref := S.reference.val.val;
  let H₀ := S.endGeometry;
  let EM := ASDWeightedGauge.EndModel;
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E;
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E;
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E;
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E;
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E;
  let endTensorSmooth := fun (H : ASDWeightedGauge.EndGeometry E) (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) =>
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    letI := H.smoothBundle;
    CovariantSobolev.SmoothTensor EM T;
  ∃ (H : ASDWeightedGauge.EndGeometry E)
    (D : ASDWeightedGauge.NativeEndConnection E H Aref) (choose : P → P),
    let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D };
    H.fiberBundle.trivializationAtlas' = H₀.fiberBundle.trivializationAtlas' ∧
    (∀ q : P, H.fiberBundle.trivializationAt' q = H₀.fiberBundle.trivializationAt' (choose q)) ∧
    (∀ (a q : P) (hq : q ∈ (H.fiberBundle.trivializationAt' a).baseSet)
      (hOld : q ∈ (H₀.fiberBundle.trivializationAt' (choose a)).baseSet),
      H.unitaryFrame a q hq = H₀.unitaryFrame (choose a) q hOld) ∧
    (R.GeometryConditions ↔ S.GeometryConditions) ∧
    (∀ T : ASDWeightedGauge.EndSection E,
      ASDWeightedGauge.SmoothEndSection E H T ↔ ASDWeightedGauge.SmoothEndSection E H₀ T) ∧
    (∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      endTensorSmooth H p T ↔ endTensorSmooth H₀ p T) ∧
    (∀ (T : ASDWeightedGauge.EndSection E), ASDWeightedGauge.SmoothEndSection E H₀ T →
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        (letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; D.val T q v) =
        (letI := H₀.fiberBundle; letI := H₀.vectorBundle; letI := H₀.smoothBundle; S.nativeEnd.val T q v)) ∧
    letI := R.endGeometry.fiberBundle;
    letI := R.endGeometry.vectorBundle;
    ∀ a : P,
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM (ASDWeightedGauge.EndFiber E) q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM (ASDWeightedGauge.EndFiber E) a).symmL ℝ q)) ∧
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM (ASDWeightedGauge.EndFiber E) q).symmL ℝ q)) := by
  intro K disk ν omega S G P E Aref H₀ EM endTensorSmooth
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  by_cases hP : Nonempty P
  · let _ : Nonempty P := hP
    let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
    obtain ⟨new, anchors, cover, hAtlas, hAt, newVector, newSmooth, hBorel⟩ :=
      SameSmoothBundleAtlasBorelPreferredFrames.same_smooth_bundle_atlas_has_actual_borel_preferred_frame_transitions
        P ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)
        H₀.fiberBundle H₀.vectorBundle H₀.smoothBundle
    let actualAt := H₀.fiberBundle.trivializationAt'
    let choose (q : P) : P :=
      anchors (CountableBorelPatch.firstIndex (fun i => (actualAt (anchors i)).baseSet) cover q)
    have hAtExact (a : P) : new.trivializationAt' a = actualAt (choose a) := hAt a
    have anchorMem (a q : P) (hq : q ∈ (new.trivializationAt' a).baseSet) :
        q ∈ (actualAt (choose a)).baseSet := by
      rw [← hAtExact a]
      exact hq
    let frame (a q : P) (hq : q ∈ (new.trivializationAt' a).baseSet) :
        E.Fiber q ≃ₗᵢ[ℂ] SU2Model :=
      H₀.unitaryFrame (choose a) q (anchorMem a q hq)
    let F := ASDWeightedGauge.EndModel
    let I := (𝓡 4).prod 𝓘(ℝ, F)
    let cNew : ChartedSpace (ModelProd (Model 4) F) (TotalSpace F (ASDWeightedGauge.EndFiber E)) :=
      letI := new
      FiberBundle.chartedSpace
    let cOld : ChartedSpace (ModelProd (Model 4) F) (TotalSpace F (ASDWeightedGauge.EndFiber E)) :=
      letI := H₀.fiberBundle
      FiberBundle.chartedSpace
    have hIdNewOld := bundle_atlas_identity (𝓡 4) new H₀.fiberBundle
      newVector H₀.vectorBundle newSmooth H₀.smoothBundle hAtlas
    have hIdOldNew := bundle_atlas_identity (𝓡 4) H₀.fiberBundle new
      H₀.vectorBundle newVector H₀.smoothBundle newSmooth hAtlas.symm
    let H : ASDWeightedGauge.EndGeometry E :=
      { fiberBundle := new
        vectorBundle := newVector
        smoothBundle := newSmooth
        inclusion_smooth := inclusion_comp_atlas_identity I _ cNew cOld _
          H₀.inclusion_smooth hIdNewOld
        unitaryFrame := frame
        frame_conjugation := by
          intro a q hq T
          change ASDAdjoint.FrobeniusEnd.toEnd _
            ((new.trivializationAt' a) ⟨q, T⟩).2 =
            (frame a q hq).toContinuousLinearEquiv.toContinuousLinearMap.comp
              ((ASDAdjoint.FrobeniusEnd.toEnd _ T).comp
                (frame a q hq).symm.toContinuousLinearEquiv.toContinuousLinearMap)
          rw [hAtExact a]
          exact H₀.frame_conjugation (choose a) q (anchorMem a q hq) T }
    run_tac do liftM (recordBoundary "ACTUAL_UNITARY_FRAMES")
    let D : ASDWeightedGauge.NativeEndConnection E H Aref :=
      NativeEndConnectionConstruction.nativeEndConnection E H S.reference
    let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
    have hGeom : R.GeometryConditions ↔ S.GeometryConditions := by
      constructor <;> intro h <;>
        exact ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
          h.parallelReduction, h.angular, h.normalReference, h.ends, h.atlasReduction,
          h.coverConnection⟩
    have hSection (T : ASDWeightedGauge.EndSection E) :
        ASDWeightedGauge.SmoothEndSection E H T ↔ ASDWeightedGauge.SmoothEndSection E H₀ T :=
      ⟨smooth_section_comp_atlas_identity (𝓡 4) I cNew cOld
          (fun q => ⟨q, T q⟩) hIdNewOld,
        smooth_section_comp_atlas_identity (𝓡 4) I cOld cNew
          (fun q => ⟨q, T q⟩) hIdOldNew⟩
    refine ⟨H, D, choose, hAtlas, hAtExact, ?_, hGeom, hSection, ?_, ?_, hBorel⟩
    · intro a q hq hOld
      rfl
    · intro p T
      constructor
      · intro hT
        apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H₀ T).mpr
        intro U hU Y hY
        exact smooth_evaluation_comp_atlas_identity (𝓡 4) I cNew cOld _ hIdNewOld
          ((EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H T).mp hT U hU Y hY)
      · intro hT
        apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H T).mpr
        intro U hU Y hY
        exact smooth_evaluation_comp_atlas_identity (𝓡 4) I cOld cNew _ hIdOldNew
          ((EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H₀ T).mp hT U hU Y hY)
    · intro T hT
      exact same_native_end_on_smooth_domain E H H₀ Aref D S.nativeEnd T
        ((hSection T).mpr hT) hT
  · refine ⟨H₀, S.nativeEnd, id, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      rfl
    · intro a q hq hOld
      rfl
    · constructor <;> intro h <;>
        exact ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
          h.parallelReduction, h.angular, h.normalReference, h.ends, h.atlasReduction,
          h.coverConnection⟩
    · intro T
      exact Iff.rfl
    · intro p T
      exact Iff.rfl
    · intro T hT q v
      rfl
    · intro a
      exact (hP ⟨a⟩).elim

run_cmd recordBoundary "ACTUAL_RAW_AND_BOTH_PREFERRED_END_READOUTS"


end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
