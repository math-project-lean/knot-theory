import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDTargetSmoothCompactExhaustionMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1001:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8d9e4a2b8ef7_B1001_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem representative_memLp {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] {μ : Measure P} (u : Lp E 2 μ) (f : P → E)
    (h : (fun q => u q) =ᵐ[μ] f) : ∃ hf : MemLp f 2 μ, hf.toLp f = u := by
  have hf := (memLp_congr_ae h).mp (Lp.memLp u)
  exact ⟨hf, Lp.ext (hf.coeFn_toLp.trans h.symm)⟩

private def singleJet {β : Fin 1 → Type*} (x : β 0) : PiLp 2 β :=
  WithLp.toLp 2 (Fin.cases (motive := β) x (fun i => Fin.elim0 i))

private theorem singleJet_tendsto {β : Fin 1 → Type*} [∀ j, TopologicalSpace (β j)]
    {f : ℕ → β 0} (v : PiLp 2 β) (hf : Tendsto f atTop (𝓝 (v 0))) :
    Tendsto (fun n => singleJet (f n)) atTop (𝓝 v) := by
  have h : Tendsto (fun n => Fin.cases (motive := β) (f n) (fun i => Fin.elim0 i) : ℕ → ∀ j : Fin 1, β j) atTop
      (𝓝 (WithLp.ofLp v)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hj := Fin.eq_zero j
    subst j
    exact hf
  exact (PiLp.continuous_toLp 2 β).continuousAt.tendsto.comp h

run_cmd recordBoundary "L2_AND_SINGLE_JET_DECLS_DONE"

private theorem smooth_cutoff_tensor_has_full_axis_lift
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ f : Completion.Ambient disk → ℝ,
        (∀ x ∈ range (Completion.surfaceMap disk), x ∉ tsupport f) →
        (∀ q : ASDGeometry.Complement G, f q.val = 0 → T q = 0) →
        ASDAdjoint.OrbifoldSmoothTensorInChart E C 0 T := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro ν omega C T hT f hAxis hZero
  let cover := ASDGeometry.uniformizingMap G ν C.chart
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let F := originalActualOffAxisCoverTensor E J C 0 T
  have hOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hCover : ContinuousOn cover U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  have hRead := original_actual_off_axis_cover_tensor_full_value E J C 0 T
  have hOff := original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order) C 0 T hT
  refine original_smooth_native_tensor_lift_is_orbifold E C 0 T F ?_ hRead
  intro z hz
  by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
  · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
  · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
      by_contra h
      exact ho ⟨hz, h⟩
    have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ tsupport f :=
      (hCover.continuousAt (hOpen.mem_nhds hz)).tendsto.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hAxis _ hzAxis))
    have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hlocal] with y hy
      by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y, hyOff⟩
        let q := ASDAdjoint.coverPoint ν C.chart y'
        have hfq : f q.val = 0 := notMem_support.mp (fun hm => hy (subset_tsupport f hm))
        have hTq : T q = 0 := hZero q hfq
        apply ContinuousMultilinearMap.ext
        intro v
        calc
          F y v = C.fiberIsometry y' (T q (fun i => ASDAdjoint.coverTangent ν C.chart y' (v i))) :=
            hRead y' v
          _ = (0 : OriginalCoverTensorSpace 0) v := by rw [hTq]; simp
      · change originalActualOffAxisCoverTensor E J C 0 T y = 0
        simp [originalActualOffAxisCoverTensor, hyOff]
    exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt

run_cmd recordBoundary "ACTUAL_FULL_AXIS_LIFT_DECL_DONE"

theorem the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure :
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
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
  let W := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 0;
  let c₀ := fun T : ASDAdjoint.CovariantTensor E 0 =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0;
  ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
    ∀ (hL : MemLp (c₀ T) 2 μ),
    ∃ (u : W) (core : ℕ → Core) (C : CompactExhaustion P) (χ : ℕ → P → ℝ),
      ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 u = hL.toLp (c₀ T) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧
        tsupport (χ n) ⊆ C (n+1) ∧
        (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧ (∀ q ∈ C n, χ n q = 1)) ∧
      (∀ n q, (core n).val.val q = χ n q • T q) ∧
      Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 (core n))
        atTop (𝓝 u.val) := by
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
  intro E J g Aref Dref b ad μ Core W c₀ T hT hL
  obtain ⟨C, χ, hχ, _, hMultipliers⟩ :=
    OriginalASDTargetSmoothCompactExhaustionMultipliers.the_original_physical_target_has_smooth_compact_exhaustion_multipliers.{0}
      G μ
  let V (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
  let read (a : Core) : ASDDomains.JetSpace μ 0 0 :=
    ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 a
  let L := hL.toLp (c₀ T)
  obtain ⟨cut, _, hCut, hConv⟩ := hMultipliers (V 0)
  have hMake (n : ℕ) : ∃ a : Core,
      (∀ q, a.val.val q = χ n q • T q) ∧ read a = singleJet (cut n L) := by
    have hcompact : HasCompactSupport (χ n) :=
      (C.isCompact (n+1)).of_isClosed_subset isClosed_closure (hχ n).2.1
    obtain ⟨χbar, _, hRead, hSupport, _, _, _⟩ :=
      OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors.the_same_original_scalar_cutoff_preserves_compact_native_target_tensors
        S (χ n) (hχ n).1 hcompact
    let Tcut : ASDAdjoint.CovariantTensor E 0 := fun q => χ n q • T q
    have hSmooth : CovariantSobolev.SmoothTensor ad Tcut :=
      original_smooth_scalar_mul_tensor E J (χ n) (hχ n).1 0 T hT
    have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ tsupport χbar := by
      intro x hx hxs
      obtain ⟨q, _, rfl⟩ := hSupport hxs
      exact q.property hx
    have hZero (q : P) (hzero : χbar q.val = 0) : Tcut q = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      change χ n q • T q v = (0 : ASDAdjoint.Fiber E q)
      rw [← hRead q, hzero]
      exact zero_smul ℝ (T q v)
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 Tcut := fun s =>
      smooth_cutoff_tensor_has_full_axis_lift E J (S.atlas.charts s) Tcut hSmooth χbar hAxis hZero
    have hJet (q : P) : c₀ Tcut q = χ n q • c₀ T q :=
      original_zero_jet_variable_scalar_mul E J g Aref Dref (χ n) 0 T q
    have hAE : (fun q => cut n L q) =ᵐ[μ] c₀ Tcut := by
      filter_upwards [hCut n L, hL.coeFn_toLp] with q hc hLq
      exact hc.trans ((congrArg (χ n q • ·) hLq).trans (hJet q).symm)
    obtain ⟨hMem, hEqual⟩ := representative_memLp (cut n L) (c₀ Tcut) hAE
    have hJetMem (j : Fin 1) : MemLp (CovariantSobolev.weightedJet ad g Dref.val b
        (fun _ => 1) Tcut j.val) 2 μ := by
      have hj := Fin.eq_zero j
      subst j
      exact hMem
    let a : Core := ⟨⟨Tcut, hSmooth, hJetMem⟩, hOrb⟩
    refine ⟨a, fun _ => rfl, ?_⟩
    apply WithLp.ofLp_injective 2
    funext j
    have hj := Fin.eq_zero j
    subst j
    change hMem.toLp (c₀ Tcut) = cut n L
    exact hEqual
  choose core hValue hJet using hMake
  let v : ASDDomains.JetSpace μ 0 0 := singleJet L
  have hLimit : Tendsto (fun n => read (core n)) atTop (𝓝 v) := by
    have hL' : Tendsto (fun n => cut n L) atTop (𝓝 (v 0)) := hConv L
    exact (singleJet_tendsto v hL').congr' (Eventually.of_forall fun n => (hJet n).symm)
  have hv : v ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0 :=
    mem_closure_of_tendsto hLimit (Eventually.of_forall fun n => mem_range_self (core n))
  let result : W := ⟨v, hv⟩
  exact ⟨result, core, C, χ, rfl, hχ, hValue, hLimit⟩

run_cmd recordBoundary "ORIGINAL_ORDER_ZERO_CLOSURE_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
