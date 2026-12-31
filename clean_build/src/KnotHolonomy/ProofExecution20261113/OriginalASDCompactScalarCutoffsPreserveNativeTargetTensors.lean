import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B992:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_80dad091c756_B992_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem compact_smooth_zero_extension {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ χ : ASDGeometry.Complement G → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      ∃ f : Completion.Ambient disk → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ q : ASDGeometry.Complement G, f q.val = χ q) ∧
        tsupport f ⊆ (fun q : ASDGeometry.Complement G => q.val) '' tsupport χ := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  intro χ hχ hcompact
  classical
  let P := ASDGeometry.Complement G
  let f : Completion.Ambient disk → ℝ := fun x =>
    if hx : x ∈ G.complementOpen then χ (⟨x, hx⟩ : P) else 0
  let imageSupport := (fun q : P => q.val) '' tsupport χ
  have hclosed : IsClosed imageSupport := (hcompact.image continuous_subtype_val).isClosed
  have hvalue : ∀ q : P, f q.val = χ q := fun q => by simp [f, q.property]
  have hzero : ∀ x ∉ imageSupport, f x = 0 := by
    intro x hx
    by_cases hp : x ∈ G.complementOpen
    · let q : P := ⟨x, hp⟩
      have hq : q ∉ tsupport χ := fun hs => hx ⟨q, hs, rfl⟩
      exact (hvalue q).trans (notMem_support.mp fun hm => hq (subset_tsupport χ hm))
    · simp [f, hp]
  refine ⟨f, ?_, hvalue, closure_minimal ?_ hclosed⟩
  · intro x
    by_cases hx : x ∈ G.complementOpen
    · let q : G.complementOpen := ⟨x, hx⟩
      have hEq : (fun w : G.complementOpen => f w.val) = χ := funext hvalue
      have hAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun w : G.complementOpen => f w.val) q := by
        rw [hEq]
        exact hχ q
      exact (contMDiffAt_subtype_iff (U := G.complementOpen) (f := f) (x := q)).mp hAt
    · have hout : x ∉ imageSupport := fun ⟨q, _, hq⟩ => hx (hq ▸ q.property)
      have hlocal : ∀ᶠ y in 𝓝 x, y ∉ imageSupport := hclosed.isOpen_compl.mem_nhds hout
      have heq : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := hlocal.mono fun y hy => hzero y hy
      exact contMDiffAt_const.congr_of_eventuallyEq heq
  · intro x hx
    by_contra hn
    exact (mem_support.mp hx) (hzero x hn)

run_cmd recordBoundary "ZERO_EXTENSION_DECL_DONE"

private theorem uniformizing_cutoff_smooth {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ f : Completion.Ambient disk → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
      (∀ x ∈ range (Completion.surfaceMap disk), x ∉ tsupport f) →
      ContDiffOn ℝ ∞ (f ∘ ASDGeometry.uniformizingMap G ν C) (ASDGeometry.uniformizingSource G ν C) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro f hf hzero
  let cover := ASDGeometry.uniformizingMap G ν C
  let U := ASDGeometry.uniformizingSource G ν C
  have hOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hcont : ContinuousOn cover U :=
    C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  intro z hz
  by_cases hn : ASDGeometry.normalProjection z = 0
  · have hnormal : KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν
        (ASDGeometry.normalProjection z) = 0 := by
      apply norm_eq_zero.mp
      rw [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm, hn, norm_zero]
    have hs : cover z ∈ range (Completion.surfaceMap disk) := by
      apply (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).2
      rw [ASDGeometry.normalUniformizingCoordinates, hnormal, map_zero, add_zero]
      constructor <;>
        simp [ASDGeometry.tangentialProjection, ContinuousLinearMap.smulRight_apply,
          EuclideanSpace.inner_single_left]
    have hlocal : ∀ᶠ y in 𝓝 z, cover y ∈ (tsupport f)ᶜ :=
      (hcont.continuousAt (hOpen.mem_nhds hz)).tendsto.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hzero _ hs))
    have heq : (f ∘ cover) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := hlocal.mono fun y hy =>
      notMem_support.mp (fun hm => hy (subset_tsupport f hm))
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · exact ((hf (cover z)).comp z (ASDGeometry.uniformizingMap_contMDiffAt G ν C hz hn)).contDiffAt.contDiffWithinAt

run_cmd recordBoundary "UNIFORMIZING_SMOOTH_DECL_DONE"

theorem the_same_original_scalar_cutoff_preserves_compact_native_target_tensors :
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
  ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
    ∃ χbar : Completion.Ambient disk → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χbar ∧
      (∀ q : P, χbar q.val = χ q) ∧
      tsupport χbar ⊆ (fun q : P => q.val) '' tsupport χ ∧
      (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart;
        let lift := χbar ∘ ASDGeometry.uniformizingMap G ν C;
        ContDiffOn ℝ ∞ lift (ASDGeometry.uniformizingSource G ν C) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C, lift z.val = χ (ASDAdjoint.coverPoint ν C z)) ∧
        ∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C →
          lift (ASDAdjoint.deckCoordinates ν k z) = lift z) ∧
      (∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
        let Tχ : ASDAdjoint.CovariantTensor S.bundle p := fun q => χ q • T q;
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tχ ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p Tχ ∧
        (∀ q ∉ tsupport χ, Tχ q = 0) ∧
        ∀ q : P,
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) Tχ 0 q =
            χ q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q) ∧
      ∀ (F : ASDClosedGraph.TwoForm S.bundle),
        (∀ q, ASDGeometry.hodgeAt (F := ASDAdjoint.Fiber S.bundle q) G S.metricData.metric q (F q) = F q) →
        let Fχ : ASDClosedGraph.TwoForm S.bundle := fun q => χ q • F q;
        (∀ q, (Fχ q).toContinuousMultilinearMap = χ q • (F q).toContinuousMultilinearMap) ∧
        ∀ q, ASDGeometry.hodgeAt (F := ASDAdjoint.Fiber S.bundle q) G S.metricData.metric q (Fχ q) = Fχ q := by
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
  intro χ hχ hCompact
  obtain ⟨χbar, hχbar, hRead, hSupport⟩ := compact_smooth_zero_extension G χ hχ hCompact
  have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ tsupport χbar := by
    intro x hx hxs
    obtain ⟨q, _, rfl⟩ := hSupport hxs
    exact q.property hx
  have hLift : ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let lift := χbar ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift (ASDGeometry.uniformizingSource G ν C) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C, lift z.val = χ (ASDAdjoint.coverPoint ν C z)) ∧
      ∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C →
        lift (ASDAdjoint.deckCoordinates ν k z) = lift z := by
    intro s
    let C := S.atlas.charts s
    refine ⟨uniformizing_cutoff_smooth G ν C.chart χbar hχbar hAxis, ?_, ?_⟩
    · intro z
      exact hRead (ASDAdjoint.coverPoint ν C.chart z)
    · intro k z hz
      exact congrArg χbar (C.deck_base k z hz)
  refine ⟨χbar, hχbar, hRead, hSupport, hLift, ?_, ?_⟩
  · intro p T hT hOrbifold Tχ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q index
      have hscalar : ContDiffOn ℝ ∞ (χ ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
        (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
      apply ((hscalar.mono inter_subset_left).smul (hT q index)).congr
      intro z hz
      exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).linear ℝ hz.2).2 _ _
    · intro s
      obtain ⟨f, hf, hValues, hDeck⟩ := hOrbifold s
      obtain ⟨hLiftSmooth, hLiftValue, hLiftDeck⟩ := hLift s
      let lift := χbar ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
      refine ⟨fun z => lift z • f z, hLiftSmooth.smul hf, ?_, ?_⟩
      · intro z v
        have hvalue : lift z.val = χ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) :=
          hLiftValue z
        simp only [smul_apply, hvalue, hValues z v, Tχ, map_smul]
      · intro k z hz v
        have hdeck : lift (ASDAdjoint.deckCoordinates ν k z) = lift z := hLiftDeck k z hz
        simp only [smul_apply, hdeck, hDeck k z hz v, map_smul]
    · intro q hq
      have hn : χ q = 0 := notMem_support.mp (fun hm => hq (subset_tsupport χ hm))
      apply ContinuousMultilinearMap.ext
      intro v
      change χ q • T q v = (0 : ASDAdjoint.Fiber S.bundle q)
      rw [hn]
      exact zero_smul ℝ (T q v)
    · intro q
      apply WithLp.ofLp_injective 2
      funext index
      simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt,
        CovariantSobolev.iteratedCovariantJet, Tχ, smul_apply,
        WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply,
        CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
        Finset.mul_sum, smul_eq_mul, one_mul]
      congr 1
      funext i
      ring
  · intro F hF Fχ
    refine ⟨fun q => rfl, ?_⟩
    intro q
    change ASDGeometry.hodgeAt G S.metricData.metric q (χ q • F q) = χ q • F q
    have hLinear : ASDGeometry.hodgeAt G S.metricData.metric q (χ q • F q) =
        χ q • ASDGeometry.hodgeAt G S.metricData.metric q (F q) := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
        ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [smul_smul]
      congr 1
      ring
    rw [hLinear, hF q]

run_cmd recordBoundary "ORIGINAL_TENSOR_CUTOFF_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors
