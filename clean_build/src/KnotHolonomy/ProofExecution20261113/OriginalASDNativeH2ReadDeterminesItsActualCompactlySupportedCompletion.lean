import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadDeterminesItsActualCompactlySupportedCompletion

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1192:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bdc6b4228922_B1192_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev M4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev Tensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => M4) Ad

private theorem smooth_supported_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Q : Set M4} (hU : IsOpen U) (hQ : IsClosed Q) (hQU : Q ⊆ U) {f : M4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hZero : EqOn f (fun _ => 0) (U \ Q)) :
    ContDiff ℝ ∞ (U.indicator f) ∧ tsupport (U.indicator f) ⊆ Q := by
  classical
  have hOff (x : M4) (hx : x ∉ Q) : U.indicator f x = 0 := by
    by_cases h : x ∈ U
    · exact (indicator_of_mem h _).trans (hZero ⟨h, hx⟩)
    · exact indicator_of_notMem h _
  refine ⟨?_, closure_minimal (fun x hx => by
    by_contra hn
    exact hx (hOff x hn)) hQ⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · apply (hf.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    exact hNear.mono fun y hy => indicator_of_mem hy _
  · have hxQ : x ∈ Qᶜ := fun hy => hx (hQU hy)
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : M4 => (0 : F)) x).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Qᶜ := hQ.isOpen_compl.mem_nhds hxQ
    exact hNear.mono fun y hy => hOff y hy

private theorem injective_on_supported_closure
    {X L N : Type*} [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace N] [T2Space N]
    (W : Set L) (hW : IsClosed W) (K : Set X)
    (read : X → L) (hRead : Continuous read)
    (native : X → N) (hNative : Continuous native) (hNativeInj : Function.Injective native)
    (restore : W → N) (hRestore : Continuous restore)
    (hCore : ∀ x ∈ K, ∃ hx : read x ∈ W, restore ⟨read x, hx⟩ = native x) :
    Set.InjOn read (closure K) := by
  have hInto : closure K ⊆ read ⁻¹' W :=
    closure_minimal (fun x hx => (hCore x hx).choose) (hW.preimage hRead)
  let fromClosure (x : closure K) : W := ⟨read x.val, hInto x.property⟩
  have hFrom : Continuous fromClosure :=
    (hRead.comp continuous_subtype_val).subtype_mk _
  have hDense : Dense (Subtype.val ⁻¹' K : Set (closure K)) := by
    intro x
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have hIm : Subtype.val '' (Subtype.val ⁻¹' K : Set (closure K)) = K := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, subset_closure hz⟩, hz, rfl⟩
    change x.val ∈ closure (Subtype.val '' (Subtype.val ⁻¹' K : Set (closure K)))
    rw [hIm]
    exact x.property
  have hEq (x : closure K) : restore (fromClosure x) = native x.val := by
    apply closure_minimal (s := Subtype.val ⁻¹' K)
      (t := {y : closure K | restore (fromClosure y) = native y.val}) ?_
      (isClosed_eq (hRestore.comp hFrom) (hNative.comp continuous_subtype_val)) (hDense x)
    intro y hy
    obtain ⟨_, he⟩ := hCore y.val hy
    exact he
  intro x hx y hy he
  apply hNativeInj
  exact (hEq ⟨x, hx⟩).symm.trans
    ((congrArg restore (Subtype.ext (show read x = read y from he))).trans (hEq ⟨y, hy⟩))

run_cmd recordBoundary "ZERO_EXTENSION_AND_SUPPORTED_CLOSURE_INVERSE_TYPED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_native_H2_read_is_injective_on_the_actual_physically_supported_core_completion :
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
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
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
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := MeasureTheory.Lp Fc 2 muQ;
    let Local := L × (Fin 4 → L) × (Fin 4 → Fin 4 → L);
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let covered : Set P := Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G ν C.chart '' Q);
    let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
    (∀ k : ℤ, MapsTo (ASDAdjoint.deckCoordinates ν k) Q Q) →
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
    ∀ (read : X →L[ℝ] Local),
      (∀ (a : Core) (x : X), x.val = coreJet a →
        ∀ θ : Model 4 → Fc, ContDiffOn ℝ ∞ θ U →
          (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
            θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
          (fun z : Model 4 => (read x).1 z) =ᵐ[muQ] θ ∧
          (∀ i, (fun z : Model 4 => (read x).2.1 i z) =ᵐ[muQ]
            (fun z => fderiv ℝ θ z (dir i))) ∧
          ∀ i j, (fun z : Model 4 => (read x).2.2 i j z) =ᵐ[muQ]
            (fun z => fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) z (dir i))) →
    let Supported := closure {x : X | ∃ a : Core, x.val = coreJet a ∧
      ∀ p : P, p ∉ covered → a.val.val p = 0};
    ∀ x y : X, x ∈ Supported → y ∈ Supported → read x = read y → x = y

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
  dsimp only
  intro hGeom hAdj hTan s Q hQ hQU hDeckQ X _hX read hRead
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let A : Set M4 := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let phi := ASDGeometry.uniformizingMap G ν C.chart
  let pc := ASDAdjoint.coverPoint ν C.chart
  let dir (i : Fin 4) : M4 := EuclideanSpace.single i 1
  let μ := S.measure
  let μQ := (volume : Measure M4).restrict Q
  let L := Lp Tensor 2 μQ
  let Local := L × (Fin 4 → L) × (Fin 4 → Fin 4 → L)
  let Native := ASDDomains.JetSpace μ 0 2
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let coreJet : Core → Native := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2
  let covered : Set P := Subtype.val ⁻¹' (phi '' Q)
  let coreSet : Set X := {x | ∃ a : Core, x.val = coreJet a ∧
    ∀ p : P, p ∉ covered → a.val.val p = 0}
  let descend : (M4 → Tensor) → ASDAdjoint.CovariantTensor E 0 :=
    actualOriginalCoverTensorDescend S hGeom s 0
  let Good (theta : M4 → Tensor) :=
    ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
    ∀ (k : ℤ) (z : M4) (v : Fin 0 → M4),
      theta (ASDAdjoint.deckCoordinates ν k z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) =
      C.isotropy k (theta z v)
  let JetRel (theta : M4 → Tensor) (y : Local) :=
    (fun z : M4 => y.1 z) =ᵐ[μQ] theta ∧
    (∀ i, (fun z : M4 => y.2.1 i z) =ᵐ[μQ] fun z => fderiv ℝ theta z (dir i)) ∧
    ∀ i j, (fun z : M4 => y.2.2 i j z) =ᵐ[μQ]
      fun z => fderiv ℝ (fun w => fderiv ℝ theta w (dir j)) z (dir i)
  let Rep : Set Local := {y | ∃ theta, Good theta ∧ JetRel theta y}
  let Z := (Submodule.span ℝ Rep).topologicalClosure
  have hReturn :
      ∃ restore : Z →L[ℝ] Native, (∀ y : Z, restore y ∈ Xnative) ∧
        ∀ (y : Z) (theta : M4 → Tensor), Good theta → JetRel theta y.val →
          ∃ c : Core, c.val.val = descend theta ∧ restore y = coreJet c :=
    @OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain.the_same_measured_full_axis_jet_closure_has_a_bounded_original_H2_return.{u}
      K disk ν omega S hGeom hAdj hTan s Q hQ hQU
  obtain ⟨restore, _, hRestore⟩ := hReturn
  run_tac liftM (recordBoundary "ACTUAL_B1164_SAME_LOCAL_JET_RETURN")
  have hU : IsOpen U := C.uniformizing_open
  have point_over (p : P) (z : M4) (hz : z ∈ Q) (he : phi z = p.val) :
      ∃ Zp : A, Zp.val = z ∧ pc Zp = p := by
    have hzA : z ∈ A := by
      refine ⟨hQU hz, ?_⟩
      change phi z ∉ Set.range (Completion.surfaceMap disk)
      rw [he]
      exact p.property
    exact ⟨⟨z, hzA⟩, rfl, Subtype.ext he⟩
  have hSaturation (z : A) : pc z ∈ covered → z.val ∈ Q := by
    rintro ⟨y, hy, he⟩
    obtain ⟨Y, hY, hP⟩ := point_over (pc z) y hy he
    obtain ⟨k, hk⟩ := actual_original_cover_point_fibers_are_integer_deck E C Y z hP.symm
    rw [hk]
    exact hDeckQ k (show Y.val ∈ Q by rw [hY]; exact hy)
  run_tac liftM (recordBoundary "EXACT_DECK_SATURATION_OF_PHYSICAL_SUPPORT")
  have hCore : ∀ x ∈ coreSet, ∃ hx : read x ∈ (Z : Set Local),
      restore ⟨read x, hx⟩ = x.val := by
    intro x hx
    obtain ⟨a, hAx, hAx0⟩ := hx
    obtain ⟨theta, htheta, hthetaRead, hthetaDeck⟩ := a.property s
    have hThetaOff : EqOn theta (fun _ => 0) (U \ Q) := by
      have hOpen : IsOpen (U \ Q) := hU.sdiff hQ.isClosed
      apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure M4)) ?_ hOpen
        (htheta.continuousOn.mono sdiff_subset) continuousOn_const
      filter_upwards [ae_restrict_mem (μ := (volume : Measure M4)) hOpen.measurableSet,
        ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hnormal
      have hzA : z ∈ A := by
        change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        rw [original_off_axis_source_eq]
        exact ⟨hz.1, hnormal⟩
      let z0 : A := ⟨z, hzA⟩
      have hOutside : pc z0 ∉ covered := fun hp => hz.2 (hSaturation z0 hp)
      change theta z = 0
      apply ContinuousMultilinearMap.ext
      intro v
      rw [show theta z v = C.fiberIsometry z0
        (a.val.val (pc z0) (fun i => ASDAdjoint.coverTangent ν C.chart z0 (v i))) from hthetaRead z0 v,
        hAx0 (pc z0) hOutside, zero_apply, map_zero, zero_apply]
    let f := U.indicator theta
    have hf := smooth_supported_extension hU hQ.isClosed hQU htheta hThetaOff
    have hEq {z : M4} (hz : z ∈ U) : f z = theta z := indicator_of_mem hz theta
    have hReadF (z : A) (v : Fin 0 → M4) :
        f z.val v = C.fiberIsometry z (a.val.val (pc z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
      rw [hEq z.property.1]
      exact hthetaRead z v
    have hGood : Good f := by
      refine ⟨hf.1, hf.2, ?_⟩
      intro k z v
      by_cases hz : z ∈ U
      · rw [hEq (C.deck_source k z hz), hEq hz]
        exact hthetaDeck k z hz v
      · have hkz : ASDAdjoint.deckCoordinates ν k z ∉ U := by
          intro hk
          have hpre := C.deck_source (-k) (ASDAdjoint.deckCoordinates ν k z) hk
          rw [actual_original_deck_coordinates_inverse] at hpre
          exact hz hpre
        change U.indicator theta (ASDAdjoint.deckCoordinates ν k z) _ =
          C.isotropy k (U.indicator theta z v)
        rw [indicator_of_notMem hkz, indicator_of_notMem hz]
        simp only [zero_apply, map_zero]
    have hRel : JetRel f (read x) := hRead a x hAx f hf.1.contDiffOn hReadF
    have hxZ : read x ∈ (Z : Set Local) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hGood, hRel⟩)
    obtain ⟨b, hb, hJet⟩ := hRestore ⟨read x, hxZ⟩ f hGood hRel
    run_tac liftM (recordBoundary "ORIGINAL_SUPPORTED_CORE_RETURNS_ON_ALL_TWENTY_ONE_JETS")
    have hCompact : HasCompactSupport f :=
      hQ.of_isClosed_subset (isClosed_tsupport _) hf.2
    have hDesc := OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s f hf.1 hCompact (hf.2.trans hQU) hGood.2.2
    have hBField : descend f = a.val.val := by
      funext p
      by_cases hp : p ∈ covered
      · obtain ⟨z, hz, he⟩ := hp
        obtain ⟨Zp, _, hP⟩ := point_over p z hz he
        rw [← hP]
        apply ContinuousMultilinearMap.ext
        intro v
        let emptyTuple := fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart Zp
          ((0 : Fin 0 → M4) i)
        have hv : v = emptyTuple := Subsingleton.elim _ _
        rw [hv]
        apply (C.fiberIsometry Zp).injective
        exact (hDesc.2.2.2.2 Zp 0).trans (hReadF Zp 0)
      · have hNot : p.val ∉ phi '' tsupport f :=
          fun hx => hp (image_mono hf.2 hx)
        exact (hDesc.2.1 p hNot).trans (hAx0 p hp).symm
    have hBA : b = a := Subtype.ext (Subtype.ext (hb.trans hBField))
    exact ⟨hxZ, hJet.trans ((congrArg coreJet hBA).trans hAx.symm)⟩
  run_tac liftM (recordBoundary "ACTUAL_DESCENT_IS_THE_SAME_SUPPORTED_NATIVE_CORE")
  have hInject : Set.InjOn read (closure coreSet) :=
    injective_on_supported_closure (Z : Set Local) (Submodule.isClosed_topologicalClosure _)
      coreSet read read.continuous Subtype.val continuous_subtype_val Subtype.val_injective
      restore restore.continuous hCore
  exact fun x y hx hy hxy => hInject hx hy hxy

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadDeterminesItsActualCompactlySupportedCompletion
