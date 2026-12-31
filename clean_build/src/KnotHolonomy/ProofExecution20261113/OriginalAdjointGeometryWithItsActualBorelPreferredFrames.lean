import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.CountableBorelPatch

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 3300000

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryWithItsActualBorelPreferredFrames

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B737:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "SAME_TOTAL_SPACE_ATLAS_BEGIN"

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

run_cmd recordBoundary "SAME_TOTAL_SPACE_IDENTITY_AND_ATLAS"

theorem the_actual_adjoint_geometry_admits_the_selected_borel_frames :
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
  ∀ (new : FiberBundle F V) (anchors : ℕ → P)
    (cover : ∀ q : P, ∃ i : ℕ, q ∈ (actualAt (anchors i)).baseSet),
    new.trivializationAtlas' = J.fiberBundle.trivializationAtlas' →
    let choose := fun q : P =>
      anchors (CountableBorelPatch.firstIndex (fun i => (actualAt (anchors i)).baseSet) cover q);
    (∀ q : P, new.trivializationAt' q = actualAt (choose q)) →
    letI : FiberBundle F V := new;
    ∀ (newVector : VectorBundle ℝ F V),
      letI : VectorBundle ℝ F V := newVector;
      ContMDiffVectorBundle ∞ F V (𝓡 4) →
      (∀ a : P,
        @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
          (fun q : P => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
          (fun q : P => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q))) →
      ∃ filled : ASDAdjoint.Geometry E,
        filled.fiberBundle = new ∧
        (∀ (a q : P) (hNew : q ∈ (filled.fiberBundle.trivializationAt' a).baseSet)
          (hOld : q ∈ (actualAt (choose a)).baseSet),
          filled.unitaryFrame a q hNew = J.unitaryFrame (choose a) q hOld) ∧
        letI : FiberBundle F V := filled.fiberBundle;
        letI : VectorBundle ℝ F V := filled.vectorBundle;
        ∀ a : P,
          @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
            (fun q : P => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
              ((trivializationAt F V a).symmL ℝ q)) ∧
          @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
            (fun q : P => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
              ((trivializationAt F V q).symmL ℝ q)) := by
  intro K disk G E J P F V actualAt new anchors cover hAtlas choose hAt newVector newSmooth hBorel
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
  let _ : FiberBundle F V := new
  let _ : VectorBundle ℝ F V := newVector
  let _ : ContMDiffVectorBundle ∞ F V (𝓡 4) := newSmooth
  let I := (𝓡 4).prod 𝓘(ℝ, F)
  let cNew : ChartedSpace (ModelProd (Model 4) F) (TotalSpace F V) :=
    FiberBundle.chartedSpace
  let cOld : ChartedSpace (ModelProd (Model 4) F) (TotalSpace F V) :=
    letI : FiberBundle F V := J.fiberBundle
    FiberBundle.chartedSpace
  have hCNew : letI := cNew; IsManifold I ∞ (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := (𝓡 4)) (n := ∞) F V
  have hCOld : letI := cOld; IsManifold I ∞ (TotalSpace F V) := by
    let _ : FiberBundle F V := J.fiberBundle
    let _ : VectorBundle ℝ F V := J.vectorBundle
    let _ : ContMDiffVectorBundle ∞ F V (𝓡 4) := J.smoothBundle
    exact Bundle.TotalSpace.isManifold (IB := (𝓡 4)) (n := ∞) F V
  have hSameAtlas : cNew.atlas = cOld.atlas := total_atlas_eq new J.fiberBundle hAtlas
  have hId := atlas_identity_smooth I cNew cOld hCNew hCOld hSameAtlas
  let anchorMem (a q : P) (hq : q ∈ (new.trivializationAt' a).baseSet) :
      q ∈ (actualAt (choose a)).baseSet := by
    rw [← hAt a]
    exact hq
  let frame (a q : P) (hq : q ∈ (new.trivializationAt' a).baseSet) :
      E.Fiber q ≃ₗᵢ[ℂ] ASDSectors.SU2Model :=
    J.unitaryFrame (choose a) q (anchorMem a q hq)
  let filled : ASDAdjoint.Geometry E :=
    { fiberBundle := new
      vectorBundle := newVector
      smoothBundle := newSmooth
      inclusion_smooth := inclusion_comp_atlas_identity I _ cNew cOld _ J.inclusion_smooth hId
      unitaryFrame := frame
      frame_conjugation := by
        intro a q hq T
        change ASDAdjoint.AdjointFiber.toEnd _
          (((new.trivializationAt' a) ⟨q, T⟩).2) = ASDAdjoint.conjugateInFrame E q (frame a q hq) T
        rw [hAt a]
        exact J.frame_conjugation (choose a) q (anchorMem a q hq) T }
  refine ⟨filled, rfl, ?_, ?_⟩
  · intro a q hNew hOld
    rfl
  · exact hBorel

run_cmd recordBoundary "ORIGINAL_ADJOINT_FRAME_AND_BOREL_READBACKS"

end KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryWithItsActualBorelPreferredFrames
