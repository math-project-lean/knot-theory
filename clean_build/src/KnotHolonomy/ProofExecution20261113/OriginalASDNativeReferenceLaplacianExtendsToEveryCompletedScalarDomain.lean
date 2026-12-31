import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianExtendsToEveryCompletedScalarDomain

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1476:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c0db2252cd01_B1476_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_reference_laplacian_is_bounded_between_all_completed_native_scalar_domains :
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
  let μ := S.measure;
  S.GeometryConditions →
    let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
    let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
    let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
    let coreJet := fun (k : ℕ) (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
    let Δ := scalarNativeDeltaCore E J g Aref Dref;
    let r := ASDDomains.coefficientDimension;
    let idx := fun j : ℕ => CovariantSobolev.JetIndex (n := 4) (r := r) 0 j;
    let source := fun (k : ℕ) (j : Fin (k+1)) => (⟨j.val+2, by omega⟩ : Fin (k+2+1));
    ∀ X : (k : ℕ) → Submodule ℝ (Jet k), (∀ k, (X k : Set (Jet k)) = Native k) →
      ∃ N : ∀ k : ℕ, X (k+2) →L[ℝ] X k,
        (∀ k, ‖N k‖ ≤ 4) ∧
        (∀ (k : ℕ) (a : Core (k+2)) (x : X (k+2)), x.val = coreJet (k+2) a →
          ∃ c : Core k, c.val.val = Δ a.val.val ∧ (N k x).val = coreJet k c) ∧
        ∀ (k : ℕ) (x : X (k+2)) (j : Fin (k+1)), ∀ᵐ q ∂μ,
          ∀ a : idx j.val,
          (N k x).val.ofLp j q a =
            -(∑ i : Fin 4, x.val.ofLp (source k j) q
              (Fin.addCases (m := CovariantSobolev.tensorRank 0 j.val) (n := 2) a.1
                (fun _ : Fin 2 => i), a.2)) := by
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
  intro E J g Aref Dref μ hGeom Jet Native Core coreJet Δ r idx source X hX
  obtain ⟨trace, ambient, hTrace, _, hAmbientNorm, hAmbientRead⟩ :=
    OriginalASDScalarHigherTraceActsOnTheActualJetSlots.the_original_negative_trace_on_the_last_two_covariant_slots_is_bounded_at_every_order S
  let value (a : ASDAdjoint.CovariantTensor E 0) (j : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) a j
  have hCoreRead (k : ℕ) (a : Core k) (j : Fin (k+1)) :
      (fun q : P => (coreJet k a).ofLp j q) =ᵐ[μ] value a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  have hCoreImage (k : ℕ) (a : Core (k+2)) :
      ∃ c : Core k, c.val.val = Δ a.val.val ∧ ambient k (coreJet (k+2) a) = coreJet k c := by
    obtain ⟨hSmooth, hOrb, hPoint⟩ :=
      OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace.the_actual_unweighted_reference_laplacian_has_the_covariant_negative_trace_at_every_order
        S hGeom a.val.val a.val.property.1
    have hOutputRead (j : Fin (k+1)) :
        (fun q : P => (ambient k (coreJet (k+2) a)).ofLp j q) =ᵐ[μ]
          value (Δ a.val.val) j.val := by
      filter_upwards [hAmbientRead k (coreJet (k+2) a) j,
        hCoreRead (k+2) a (source k j)] with q hq hInput
      apply PiLp.ext
      intro i
      change (ambient k (coreJet (k+2) a)).ofLp j q i = value (Δ a.val.val) j.val q i
      change (ambient k (coreJet (k+2) a)).ofLp j q =
        trace j.val ((coreJet (k+2) a).ofLp (source k j) q) at hq
      change (coreJet (k+2) a).ofLp (source k j) q = value a.val.val (j.val+2) q at hInput
      rw [hq, hInput, hTrace]
      exact (hPoint j.val q i).symm
    have hIntegrable (j : Fin (k+1)) : MemLp (value (Δ a.val.val) j.val) 2 μ :=
      (memLp_congr_ae (hOutputRead j)).mp
        (Lp.memLp ((ambient k (coreJet (k+2) a)).ofLp j))
    let c : Core k := ⟨⟨Δ a.val.val, hSmooth, hIntegrable⟩, hOrb a.property⟩
    refine ⟨c, rfl, ?_⟩
    apply PiLp.ext
    intro j
    apply Lp.ext
    exact (hOutputRead j).trans (hCoreRead k c j).symm
  run_tac liftM (recordBoundary "EXACT_SMOOTH_CORE_AND_ALL_L2_TRACE_SLOTS")
  have hMaps (k : ℕ) (x : X (k+2)) : ambient k x.val ∈ X k := by
    have hx : x.val ∈ closure (range (coreJet (k+2))) := by
      change x.val ∈ Native (k+2)
      rw [← hX (k+2)]
      exact x.property
    change ambient k x.val ∈ (X k : Set (Jet k))
    rw [hX k]
    change x.val ∈ (ambient k) ⁻¹' closure (range (coreJet k))
    have hRange : range (coreJet (k+2)) ⊆ (ambient k) ⁻¹' closure (range (coreJet k)) := by
      rintro _ ⟨a,rfl⟩
      obtain ⟨c, _, h⟩ := hCoreImage k a
      change ambient k (coreJet (k+2) a) ∈ closure (range (coreJet k))
      rw [h]
      exact subset_closure (mem_range_self c)
    exact closure_minimal hRange (isClosed_closure.preimage (ambient k).continuous) hx
  let N (k : ℕ) : X (k+2) →L[ℝ] X k :=
    ((ambient k).domRestrict (X (k+2))).codRestrict (X k) (hMaps k)
  refine ⟨N, ?_, ?_, ?_⟩
  · intro k
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖ambient k x.val‖ ≤ 4 * ‖x.val‖
    exact ((ambient k).le_opNorm x.val).trans
      (mul_le_mul_of_nonneg_right (hAmbientNorm k) (norm_nonneg _))
  · intro k a x hx
    obtain ⟨c, hTensor, hJet⟩ := hCoreImage k a
    refine ⟨c, hTensor, ?_⟩
    change ambient k x.val = coreJet k c
    exact (congrArg (ambient k) hx).trans hJet
  · intro k x j
    filter_upwards [hAmbientRead k x.val j] with q hq a
    change (ambient k x.val).ofLp j q a = _
    change (ambient k x.val).ofLp j q = trace j.val (x.val.ofLp (source k j) q) at hq
    rw [hq, hTrace]

run_cmd recordBoundary "CLOSED_NATIVE_TRACE_BOUND_AND_ALL_AE_SLOTS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianExtendsToEveryCompletedScalarDomain
