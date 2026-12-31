import KnotHolonomy.ProofExecution20261113.OriginalASDZeroGradientGivesActualParallelScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
import KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParallelScalarVanishesOnTheActualComplement

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1394:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_594ecc52b20e_B1394_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



open OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
open OriginalASDCompletedComplementPreservesNativeCoreConnectedness
open OriginalASDMetricVolumeHasFullSupport
open OriginalASDZeroGradientGivesActualParallelScalar
open OriginalASDBothActualEndsHaveInfiniteVolumeTails

set_option linter.style.haveILetI false in
theorem the_same_zero_energy_reference_scalar_vanishes_using_the_actual_outgoing_infinite_tail :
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
  S.GeometryConditions →
  let A := S.reference;
  let DA := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let β := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let iso := originalScalarGradientCoefficientIsometry r;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let zero := fun (T : Tensor) => CovariantSobolev.weightedJet ad g DA.val β
    (fun _ => 1) T (0 : ℕ);
  let grad := fun (T : Tensor) (p : P) => iso
    (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) =>
    ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (time : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      time e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Measurable (time e)) →
    let step : Bool → ℝ → P → ℝ := by
      classical
      exact fun e a q =>
        if q ∈ region e then Real.smoothTransition (time e q - a) else 0;
    ∀ (T V ζ : Tensor) (c : ℝ),
      T = (fun q => V q + c • (step false 2 q • ζ q)) →
      CovariantSobolev.SmoothTensor ad T → MemLp (zero V) 2 μ →
      (∀ᵐ q ∂μ, grad T q = 0) →
      (∀ q : P, T q 0 = 0) ∧ T = 0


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
  intro E J
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ hGeom A DA ad β r iso Tensor zero grad cyl off
    region time hOpen hDisj hRegion hClock hTime step T V ζ c hCorrection hSmooth hV hGrad
  have hCore := same_actual_global_blowup_is_connected_over_the_same_shell disk
  letI : PreconnectedSpace P :=
    (same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core S
      hCore.2.2.2.2).2.2.2
  have hPositive : Measure.IsOpenPosMeasure μ :=
    the_same_original_metric_volume_is_positive_on_every_nonempty_open_set G g μ hGeom.volume
  have hParallel := the_same_native_scalar_with_ae_zero_gradient_is_parallel_and_has_locally_constant_norm
    S hPositive A DA T hSmooth hGrad
  let normSq (q : P) : ℝ := ‖T q 0‖ ^ 2
  have hLocallyConstant : IsLocallyConstant normSq :=
    (IsLocallyConstant.iff_eventually_eq normSq).2 hParallel.2
  have hCommonNorm (p q : P) : ‖T q 0‖ = ‖T p 0‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hLocallyConstant.apply_eq_of_preconnectedSpace q p)
  run_tac liftM (recordBoundary "ACTUAL_COMPLEMENT_PARALLEL_NORM_IS_CONSTANT")
  let C : Set P := {q | q ∈ region true ∧ (4 : ℝ) ≤ time true q}
  have hC : MeasurableSet C ∧ μ C = ⊤ :=
    (each_same_original_physical_end_tail_has_infinite_volume
      S hGeom region time hOpen hRegion hClock hTime).2 true 4
  have hInf : μ.restrict C Set.univ = ⊤ := (Measure.restrict_apply_univ C).trans hC.2
  have hTailEval (q : P) (hq : q ∈ C) : T q 0 = V q 0 := by
    have hOff : q ∉ region false := fun hin => Set.disjoint_left.mp hDisj hin hq.1
    have hStep : step false 2 q = 0 := by simp [step, hOff]
    have he := congrArg (fun U : Tensor => U q 0) hCorrection
    change T q 0 = V q 0 + c • (step false 2 q • ζ q 0) at he
    rwa [hStep, zero_smul, smul_zero, add_zero] at he
  have hOriginalNorm (U : Tensor) (q : P) : ‖zero U q‖ = ‖U q 0‖ := by
    have he := congrFun (original_zero_weighted_jet_eq_weighted_tensor E J g A.val.val DA U) q
    change zero U q = CovariantWeakSobolev.weightedTensor ad g β (fun _ => 1) U q at he
    rw [he]
    have hRead : CovariantWeakSobolev.weightedTensor ad g β (fun _ => 1) U q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q β (U q) := by
      simp only [CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rw [hRead]
    exact original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (U q)
  have hValue (p : P) : T p 0 = 0 := by
    have hAE : (fun q : P => ‖zero V q‖) =ᵐ[μ.restrict C] (fun _ => ‖T p 0‖) := by
      filter_upwards [ae_restrict_mem (μ := μ) hC.1] with q hq
      exact (hOriginalNorm V q).trans
        ((congrArg norm (hTailEval q hq)).symm.trans (hCommonNorm p q))
    have hLp : MemLp (fun _ : P => ‖T p 0‖) 2 (μ.restrict C) :=
      MemLp.ae_eq hAE (MemLp.norm (MemLp.restrict C hV))
    rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hLp with h | h
    · exact norm_eq_zero.mp h
    · rw [hInf] at h
      exact (lt_irrefl _ h).elim
  run_tac liftM (recordBoundary "SAME_OUTGOING_TAIL_FORCES_ZERO_FIBER_VALUE")
  refine ⟨hValue, ?_⟩
  funext q
  apply ContinuousMultilinearMap.ext
  intro y
  have hy : y = 0 := Subsingleton.elim _ _
  rw [hy]
  change T q 0 = 0
  exact hValue q

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParallelScalarVanishesOnTheActualComplement
