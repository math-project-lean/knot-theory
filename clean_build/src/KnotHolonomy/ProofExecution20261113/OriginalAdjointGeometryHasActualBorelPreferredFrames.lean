import KnotHolonomy.ProofExecution20261113.SameSmoothBundleAtlasBorelPreferredFrames
import KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryWithItsActualBorelPreferredFrames

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryHasActualBorelPreferredFrames

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B742:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "SAME_BUNDLE_ATLAS_BEGIN"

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

private theorem smooth_sections_of_same_bundle_atlas
    {P X H F : Type*} [TopologicalSpace P] [TopologicalSpace H] [ChartedSpace H P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)]
    (I : ModelWithCorners ℝ X H) [IsManifold I ∞ P]
    (first second : FiberBundle F V)
    (vFirst : letI := first; VectorBundle ℝ F V)
    (vSecond : letI := second; VectorBundle ℝ F V)
    (sFirst : letI := first; letI := vFirst; ContMDiffVectorBundle ∞ F V I)
    (sSecond : letI := second; letI := vSecond; ContMDiffVectorBundle ∞ F V I)
    (hAtlas : first.trivializationAtlas' = second.trivializationAtlas')
    (s : ∀ q, V q) :
    (letI := first; ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace F V))) ↔
    (letI := second; ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace F V))) := by
  let IProd := I.prod 𝓘(ℝ, F)
  let cFirst : ChartedSpace (ModelProd H F) (TotalSpace F V) :=
    letI := first
    FiberBundle.chartedSpace
  let cSecond : ChartedSpace (ModelProd H F) (TotalSpace F V) :=
    letI := second
    FiberBundle.chartedSpace
  have hFirst : letI := cFirst; IsManifold IProd ∞ (TotalSpace F V) := by
    let _ := first
    let _ := vFirst
    let _ := sFirst
    exact Bundle.TotalSpace.isManifold (IB := I) (n := ∞) F V
  have hSecond : letI := cSecond; IsManifold IProd ∞ (TotalSpace F V) := by
    let _ := second
    let _ := vSecond
    let _ := sSecond
    exact Bundle.TotalSpace.isManifold (IB := I) (n := ∞) F V
  have hTotal : cFirst.atlas = cSecond.atlas := total_atlas_eq first second hAtlas
  let sTotal (q : P) : TotalSpace F V := ⟨q, s q⟩
  exact ⟨smooth_section_comp_atlas_identity I IProd cFirst cSecond sTotal
      (atlas_identity_smooth IProd cFirst cSecond hFirst hSecond hTotal),
    smooth_section_comp_atlas_identity I IProd cSecond cFirst sTotal
      (atlas_identity_smooth IProd cSecond cFirst hSecond hFirst hTotal.symm)⟩

run_cmd recordBoundary "BOTH_SMOOTH_SECTION_IMPLICATIONS"

theorem the_original_adjoint_geometry_has_actual_borel_preferred_frame_readouts :
∀ {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle.{u} disk G)
  (J : ASDAdjoint.Geometry E),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
  let F := ASDAdjoint.AdjointModel;
  let V := ASDAdjoint.Fiber E;
  let actualAt := fun q : P => J.fiberBundle.trivializationAt' q;
  ∃ (filled : ASDAdjoint.Geometry E) (choose : P → P),
    filled.fiberBundle.trivializationAtlas' = J.fiberBundle.trivializationAtlas' ∧
    (∀ q : P, filled.fiberBundle.trivializationAt' q = actualAt (choose q)) ∧
    (∀ (a q : P) (hNew : q ∈ (filled.fiberBundle.trivializationAt' a).baseSet)
      (hOld : q ∈ (actualAt (choose a)).baseSet),
      filled.unitaryFrame a q hNew = J.unitaryFrame (choose a) q hOld) ∧
    (∀ T : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E filled T ↔ ASDAdjoint.SmoothSection E J T) ∧
    letI : FiberBundle F V := filled.fiberBundle;
    letI : VectorBundle ℝ F V := filled.vectorBundle;
    ∀ a : P,
      @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
        (fun q : P => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V a).symmL ℝ q)) ∧
      @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
        (fun q : P => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V q).symmL ℝ q)) := by
  intro K disk G E J P F V actualAt
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  by_cases hP : Nonempty P
  · let _ : Nonempty P := hP
    let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
    obtain ⟨new, anchors, cover, hAtlas, hAt, newVector, newSmooth, hNewBorel⟩ :=
      SameSmoothBundleAtlasBorelPreferredFrames.same_smooth_bundle_atlas_has_actual_borel_preferred_frame_transitions
        P F V J.fiberBundle J.vectorBundle J.smoothBundle
    let choose (q : P) : P :=
      anchors (CountableBorelPatch.firstIndex (fun i => (actualAt (anchors i)).baseSet) cover q)
    obtain ⟨filled, hBundle, hFrame, hBorel⟩ :=
      OriginalAdjointGeometryWithItsActualBorelPreferredFrames.the_actual_adjoint_geometry_admits_the_selected_borel_frames
        G E J new anchors cover hAtlas hAt newVector newSmooth hNewBorel
    have hAtlasFilled : filled.fiberBundle.trivializationAtlas' = J.fiberBundle.trivializationAtlas' :=
      (congrArg (fun B : FiberBundle F V => B.trivializationAtlas') hBundle).trans hAtlas
    refine ⟨filled, choose, hAtlasFilled, ?_, hFrame, ?_, hBorel⟩
    · intro q
      exact (congrArg (fun B : FiberBundle F V => B.trivializationAt' q) hBundle).trans (hAt q)
    · intro T
      unfold ASDAdjoint.SmoothSection
      exact smooth_sections_of_same_bundle_atlas (𝓡 4) filled.fiberBundle J.fiberBundle
        filled.vectorBundle J.vectorBundle filled.smoothBundle J.smoothBundle hAtlasFilled T
  · refine ⟨J, id, rfl, ?_, ?_, ?_, ?_⟩
    · intro q
      rfl
    · intro a q hNew hOld
      rfl
    · intro T
      exact Iff.rfl
    · intro a
      exact (hP ⟨a⟩).elim

run_cmd recordBoundary "ACTUAL_B735_B737_FRAME_AND_BOREL_READBACKS"

end KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryHasActualBorelPreferredFrames
