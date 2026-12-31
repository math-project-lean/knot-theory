import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1046:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_643e699be336_B1046_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1046" then
    IO.FS.withFile "B1046_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private def restrictSobolev
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p l k : ℕ) (hlk : l ≤ k)
    (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p l :=
  ⟨actualOriginalJetRestriction S p l k hlk x.val,
    actual_original_jet_restriction_maps_sobolev_set S p l k hlk x.val x.property⟩

private theorem physicalRealization_restrictSobolev
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p l k : ℕ) (hlk : l ≤ k)
    (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (r : ASDAdjoint.CovariantTensor S.bundle p)
    (h : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k S.weight x r) :
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p l S.weight
      (restrictSobolev S p l k hlk x) r := by
  have hZero :
      ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l (restrictSobolev S p l k hlk x) =
      ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k x := by
    change (actualOriginalJetRestriction S p l k hlk x.val) 0 = x.val 0
    rw [actual_original_jet_restriction_value]
    rfl
  unfold ASDDomains.PhysicalRealization at h ⊢
  rw [hZero]
  exact h

run_cmd recordBoundary "RESTRICTION_PRESERVES_THE_SAME_PHYSICAL_ZERO_JET"


theorem the_same_physical_linearization_core_graph_and_its_closure_restrict_in_order :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  ∀ (l k : ℕ) (hlk : l ≤ k) (a : ASDAdjoint.CovariantTensor E 1),
    let read := fun x : XT k × YT k =>
      (actualOriginalJetRestriction S 1 l k hlk x.1,
       actualOriginalTargetJetRestriction S l k hlk x.2);
    MapsTo read
      (ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ a)
      (ASDLinearization.CoreGraph E J S.atlas g μ S.reference D l φ a) ∧
    MapsTo read
      (ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D k φ a)
      (ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D l φ a) := by
  intro K disk ν omega S G P E J g μ D φ XT YT l k hlk a read
  run_tac liftM (recordBoundary "ORIGINAL_CORE_GRAPH_BINDERS_INTRODUCED")
  let R := actualOriginalJetRestriction S 1 l k hlk
  let T := actualOriginalTargetJetRestriction S l k hlk
  have hContinuous : Continuous read := R.continuous.fst'.prodMk T.continuous.snd'
  have hCore : MapsTo read
      (ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ a)
      (ASDLinearization.CoreGraph E J S.atlas g μ S.reference D l φ a) := by
    intro uv huv
    obtain ⟨b, u0, u2, r0, r2, F, hInput, hOutput, hTarget, hPhysical0, hPhysical2,
      hExterior, hNegativeCodifferential, hSelfDual⟩ := huv
    let lowOrder := Nat.sub_le_sub_right hlk 1
    let bLow := actualOriginalCoreRestriction S 1 l k hlk b
    let u0Low := restrictSobolev S 0 (l-1) (k-1) lowOrder u0
    let u2Low := restrictSobolev S 2 (l-1) (k-1) lowOrder u2
    have hVariation :
        ASDLinearization.physicalVariation E J S.atlas g μ S.reference D l φ bLow =
        ASDLinearization.physicalVariation E J S.atlas g μ S.reference D k φ b := rfl
    refine ⟨bLow, u0Low, u2Low, r0, r2, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSelfDual⟩
    · change R uv.1 = _
      exact (congrArg R hInput).trans
        (actual_original_core_restriction_jet_value S 1 l k hlk b)
    · change T uv.2 = WithLp.toLp 2 (u0Low.val, u2Low.val)
      exact (congrArg T hOutput).trans (actual_original_target_jet_restriction_value S l k hlk _)
    · exact actual_original_target_jet_restriction_maps_target_set S l k hlk uv.2 hTarget
    · exact physicalRealization_restrictSobolev S 0 (l-1) (k-1) lowOrder u0 r0 hPhysical0
    · exact physicalRealization_restrictSobolev S 2 (l-1) (k-1) lowOrder u2 r2 hPhysical2
    · rw [hVariation]
      exact hExterior
    · rw [hVariation]
      exact hNegativeCodifferential
  run_tac liftM (recordBoundary "SAME_PHYSICAL_CORE_WITH_ORIGINAL_EXTERIOR_AND_SELF_DUAL_DATA")
  exact ⟨hCore,hCore.closure hContinuous⟩


theorem the_same_actual_native_realizations_commute_with_literal_order_inclusion :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  ∀ (l k : ℕ) (hlk : l ≤ k) (a : ASDAdjoint.CovariantTensor E 1),
    ∀ (SXl : Submodule ℝ (XT l)) (SXk : Submodule ℝ (XT k))
      (TYl : Submodule ℝ (YT l)) (TYk : Submodule ℝ (YT k))
      (Pl : SXl →L[ℝ] TYl) (Pk : SXk →L[ℝ] TYk)
      (hl : ASDLinearization.Realizes E J S.atlas g μ S.reference D l φ a SXl TYl Pl)
      (hk : ASDLinearization.Realizes E J S.atlas g μ S.reference D k φ a SXk TYk Pk),
      let RX := actualOriginalSourceCarrierRestriction S l k hlk SXl SXk hl.1 hk.1;
      let RY := actualOriginalTargetCarrierRestriction S l k hlk TYl TYk hl.2.1 hk.2.1;
      RY.comp Pk = Pl.comp RX := by
  intro K disk ν omega S G P E J g μ D φ XT YT l k hlk a
    SXl SXk TYl TYk Pl Pk hl hk RX RY
  run_tac liftM (recordBoundary "ORIGINAL_HIGH_AND_LOW_REALIZATION_BINDERS_INTRODUCED")
  apply ContinuousLinearMap.ext
  intro x
  change RY (Pk x) = Pl (RX x)
  have hHigh : ((x : XT k), (Pk x : YT k)) ∈
      ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D k φ a := by
    rw [← hk.2.2.2.2]
    exact mem_range_self x
  have hMap := (the_same_physical_linearization_core_graph_and_its_closure_restrict_in_order
    S l k hlk a).2
  have hLow : ((RX x : XT l), (RY (Pk x) : YT l)) ∈
      ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D l φ a :=
    hMap hHigh
  rw [← hl.2.2.2.2] at hLow
  obtain ⟨z,hz⟩ := hLow
  have hx : z = RX x := Subtype.ext (congrArg Prod.fst hz)
  apply Subtype.ext
  simpa only [hx] using (congrArg Prod.snd hz).symm

run_cmd recordBoundary "THE_SAME_BOUNDED_NATIVE_REALIZATIONS_COMMUTE_WITH_RESTRICTION"


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization
