import KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryHasActualBorelPreferredFrames
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

namespace KnotHolonomy.ProofExecution20261113.OriginalRawWithActualSelectedAdjointConnection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B743:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_ORIGINAL_SMOOTH_TEST_BEGIN"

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

run_cmd recordBoundary "ACTUAL_ORIGINAL_SMOOTH_TEST_SURJECTIVITY"

set_option linter.unusedTactic false in
theorem the_actual_raw_has_selected_frames_with_the_same_native_connection_on_its_smooth_domain :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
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

  let H := Model 4;
  let W := TangentSpace (𝓡 4) (M := P);
  let tanPreferred := fun a q : P =>
    ((trivializationAt H W q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt H W a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt H W a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt H W q).symmL ℝ q);
  (∀ a : P,
    @Measurable P (H →L[ℝ] H) (borel P) (borel (H →L[ℝ] H)) (tanPreferred a) ∧
    @Measurable P (H →L[ℝ] H) (borel P) (borel (H →L[ℝ] H)) (tanFixed a)) →
  ∃ selected : ASDAdjoint.Geometry E,
    let nextD := NativeAdjointConnectionConstruction.nativeAdjointConnection E selected S.reference;
    let R : ASDSetup.Raw.{u} disk ν omega :=
      { S with adjoint := selected, nativeAdjoint := nextD };
    let oldD := fun (T : ASDAdjoint.Section E) (q : P) (v : W q) =>
      letI := S.adjoint.fiberBundle;
      letI := S.adjoint.vectorBundle;
      letI := S.adjoint.smoothBundle;
      S.nativeAdjoint.val T q v;
    let readD := fun (T : ASDAdjoint.Section E) (q : P) (v : W q) =>
      letI := selected.fiberBundle;
      letI := selected.vectorBundle;
      letI := selected.smoothBundle;
      nextD.val T q v;
    (∀ T : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E selected T ↔ ASDAdjoint.SmoothSection E S.adjoint T) ∧
    (∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E S.adjoint T →
      ∀ (q : P) (v : W q), readD T q v = oldD T q v) ∧
    (∀ s : Completion.Surface disk, ∀ C : H → H →L[ℝ] F →L[ℝ] F,
      ASDAdjoint.CoverConnectionCondition E (R.atlas.charts s) R.adjoint
        R.reference.val.val R.nativeAdjoint C ↔
      ASDAdjoint.CoverConnectionCondition E (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint C) ∧
    (R.GeometryConditions ↔ S.GeometryConditions) ∧
    letI : FiberBundle F V := R.adjoint.fiberBundle;
    letI : VectorBundle ℝ F V := R.adjoint.vectorBundle;
    let adjPreferred := fun a q : P =>
      ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F V a).symmL ℝ q);
    let adjFixed := fun a q : P =>
      ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F V q).symmL ℝ q);
    ∀ a : P,
      @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F)) (adjPreferred a) ∧
      @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F)) (adjFixed a) ∧
      @Measurable P (H →L[ℝ] H) (borel P) (borel (H →L[ℝ] H)) (tanPreferred a) ∧
      @Measurable P (H →L[ℝ] H) (borel P) (borel (H →L[ℝ] H)) (tanFixed a) := by
  intro K disk ν omega S G E P F V H W tanPreferred tanFixed hTan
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
  obtain ⟨selected, _choose, _hAtlas, _hAt, _hFrame, hSmooth, hAdj⟩ :=
    OriginalAdjointGeometryHasActualBorelPreferredFrames.the_original_adjoint_geometry_has_actual_borel_preferred_frame_readouts
      G E S.adjoint
  refine ⟨selected, ?_⟩
  intro nextD R oldD readD
  have hSame (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E S.adjoint T)
      (q : P) (v : W q) : readD T q v = oldD T q v := by
    have hNewT := (hSmooth T).mpr hT
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (readD T q v) =
      ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (oldD T q v)
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨σ, hσ, hσq⟩ := smooth_original_test_at E q w
    have hRead : ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (readD T q v) (σ q) =
        ASDAdjoint.derivativeAction E S.reference.val.val T σ q v :=
      nextD.property.2 T σ hNewT hσ q v
    have hOld : ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (oldD T q v) (σ q) =
        ASDAdjoint.derivativeAction E S.reference.val.val T σ q v :=
      S.nativeAdjoint.property.2 T σ hT hσ q v
    rw [← hσq]
    exact hRead.trans hOld.symm
  run_tac do liftM (recordBoundary "SAME_POINTWISE_NATIVE_DERIVATIVE")
  have hCover (s : Completion.Surface disk) (C : H → H →L[ℝ] F →L[ℝ] F) :
      ASDAdjoint.CoverConnectionCondition E (R.atlas.charts s) R.adjoint
        R.reference.val.val R.nativeAdjoint C ↔
      ASDAdjoint.CoverConnectionCondition E (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint C := by
    let L := S.atlas.charts s
    change ASDAdjoint.CoverConnectionCondition E L selected S.reference.val.val nextD C ↔
      ASDAdjoint.CoverConnectionCondition E L S.adjoint S.reference.val.val S.nativeAdjoint C
    unfold ASDAdjoint.CoverConnectionCondition
    constructor
    · intro h
      refine ⟨h.1, h.2.1, ?_⟩
      intro T hT z v
      have hEq := hSame T hT (ASDAdjoint.coverPoint ν L.chart z) (ASDAdjoint.coverTangent ν L.chart z v)
      exact (h.2.2 T ((hSmooth T).mpr hT) z v).trans (congrArg (L.fiberIsometry z) hEq)
    · intro h
      refine ⟨h.1, h.2.1, ?_⟩
      intro T hT z v
      have hOld := (hSmooth T).mp hT
      have hEq := hSame T hOld (ASDAdjoint.coverPoint ν L.chart z) (ASDAdjoint.coverTangent ν L.chart z v)
      exact (h.2.2 T hOld z v).trans (congrArg (L.fiberIsometry z) hEq.symm)
  have hGeom : R.GeometryConditions ↔ S.GeometryConditions := by
    constructor <;> intro h <;>
      refine ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
        h.parallelReduction, h.angular, h.normalReference, h.ends, h.atlasReduction, ?_⟩
    · intro s
      obtain ⟨C, hC⟩ := h.coverConnection s
      exact ⟨C, (hCover s C).mp hC⟩
    · intro s
      obtain ⟨C, hC⟩ := h.coverConnection s
      exact ⟨C, (hCover s C).mpr hC⟩
  refine ⟨hSmooth, hSame, hCover, hGeom, ?_⟩
  dsimp only
  intro a
  exact ⟨(hAdj a).1, (hAdj a).2, (hTan a).1, (hTan a).2⟩

run_cmd recordBoundary "SAME_COVER_CONDITIONS_AND_FOUR_BOREL_READBACKS"

end KnotHolonomy.ProofExecution20261113.OriginalRawWithActualSelectedAdjointConnection
