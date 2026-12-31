import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothReferenceCokernelSatisfiesItsPointwiseNativeHarmonicEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameSmoothReferenceCokernelSuppliesHarmonicAndZeroCartanData

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1400:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b0935412e5f3_B1400_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_native_smooth_representative_has_the_original_harmonic_equation_and_zero_cartan_pairing :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  ∀ (Y : Submodule ℝ (Jet 0)), (Y : Set (Jet 0)) = Native 0 →
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Z := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 0;
  let coef := fun (T : Tensor) (p : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g p ASDDomains.coefficientBasis (T p) : Z);
  let φ := S.weight;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  let Δref := scalarNativeDeltaCore E J g Aref Dref;
  let Nnative := fun (T : Tensor) (p : P) => (φ p)⁻¹ •
    Δref (fun q => φ q • T q) p 0;
  ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (liftCore : Core 2 → X) (readY : Y → Tensor) (cR : Tensor)
    (Nref : X →L[ℝ] Y) (gRef : ℝ →L[ℝ] Y)
    (LrefExt : WithLp 2 (X × ℝ) →L[ℝ] Y),
    (∀ y : Y, (fun p : P => coef (readY y) p) =ᵐ[μ]
      fun p => φ p • zeroY y p) →
    (∀ a : Core 2, ∀ᵐ p : P ∂μ,
      readY (Nref (liftCore a)) p 0 = Δref (fun q => φ q • a.val.val q) p 0) →
    (∀ c : ℝ, ∀ᵐ p : P ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) →
    (∀ x : WithLp 2 (X × ℝ), LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) →
    let u := fun (y : Y) (p : P) => (φ p)⁻¹ • readY y p;
    let v := fun (y : Y) (p : P) => ((φ p)^2)⁻¹ • readY y p;
    ∀ (y : Y), y ∈ LrefExt.rangeᗮ →
      ∀ T : Tensor, CovariantSobolev.SmoothTensor ad T →
        (∀ᵐ p : P ∂μ, T p 0 = v y p 0) →
        (∀ᵐ p : P ∂μ, φ p • T p 0 = u y p 0) ∧
        MemLp (fun p : P => ‖φ p • T p 0‖) 2 μ ∧
        (∀ a : Core 2,
          Integrable (fun p : P => inner ℝ (T p 0) (Δref (fun q => φ q • a.val.val q) p 0)) μ ∧
          (∫ p : P, inner ℝ (T p 0) (Δref (fun q => φ q • a.val.val q) p 0) ∂μ) = 0) ∧
        (∀ p : P, Δref T p 0 = 0) ∧
        Integrable (fun p : P => inner ℝ (T p 0) (Δref cR p 0)) μ ∧
        (∫ p : P, inner ℝ (T p 0) (Δref cR p 0) ∂μ) = 0 ∧
        ((∀ᵐ p : P ∂μ, T p 0 = 0) ↔ y = 0) := by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩

  intro E J g Aref Dref ad hGeom hReg Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan
    μ Core Native Jet coreJet Y hY Tensor Z coef φ zeroY Δref Nnative
    X iX nX liftCore readY cR Nref gRef LrefExt hRead hCore hColumn hExt u₀ v₀ y hy T hT hSame
  obtain ⟨hValues,_,_,hCokernel⟩ :=
    OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests.the_actual_reference_cokernel_supplies_the_same_normalized_weak_equation_and_cartan_test
      S hGeom hReg hAdj hTan Y hY X liftCore readY cR Nref gRef LrefExt hRead hCore hColumn hExt
  obtain ⟨hUV,_,hMemU,hDetect⟩ := hValues y
  obtain ⟨hWeak,hCartan,hCartanZero⟩ := hCokernel y hy
  obtain ⟨_,_,hWeight,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  have hNonzero (p : P) : φ p ≠ 0 := (hWeight p).1.ne'
  have hScaled : ∀ᵐ p : P ∂μ, φ p • T p 0 = u₀ y p 0 := by
    filter_upwards [hSame] with p hp
    have hEval : u₀ y p 0 = φ p • v₀ y p 0 :=
      congrArg (fun τ : TangentSpace (𝓡 4) p [×0]→L[ℝ] Adj p => τ 0) (hUV p)
    exact (congrArg (fun z : Adj p => φ p • z) hp).trans hEval.symm
  have hMem : MemLp (fun p : P => ‖φ p • T p 0‖) 2 μ :=
    (memLp_congr_ae (hScaled.mono fun p hp => congrArg norm hp)).mpr hMemU
  have hCoreT (a : Core 2) :
      Integrable (fun p : P => inner ℝ (T p 0) (Δref (fun q => φ q • a.val.val q) p 0)) μ ∧
      (∫ p : P, inner ℝ (T p 0) (Δref (fun q => φ q • a.val.val q) p 0) ∂μ) = 0 := by
    let W := fun q : P => φ q • a.val.val q
    have hCancel : (fun p : P => inner ℝ (u₀ y p 0) (Nnative a.val.val p)) =ᵐ[μ]
        (fun p : P => inner ℝ (T p 0) (Δref W p 0)) := by
      filter_upwards [hScaled] with p hp
      change inner ℝ (u₀ y p 0) ((φ p)⁻¹ • Δref W p 0) = inner ℝ (T p 0) (Δref W p 0)
      rw [← hp,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
        mul_inv_cancel₀ (hNonzero p),one_mul]
    exact ⟨(hWeak a).1.congr hCancel,(integral_congr_ae hCancel.symm).trans (hWeak a).2⟩
  run_tac liftM (recordBoundary "SAME_REFERENCE_COKERNEL_READ_AND_TESTS")
  have hHarm : ∀ p : P, Δref T p 0 = 0 :=
    (OriginalASDSmoothReferenceCokernelSatisfiesItsPointwiseNativeHarmonicEquation.the_same_smooth_reference_cokernel_is_pointwise_native_harmonic
      S hGeom hReg hAdj hTan T hT hCoreT).2
  have hCartanRead : (fun p : P => inner ℝ (v₀ y p 0) (Δref cR p 0)) =ᵐ[μ]
      (fun p : P => inner ℝ (T p 0) (Δref cR p 0)) :=
    hSame.mono fun p hp => congrArg (fun z : Adj p => inner ℝ z (Δref cR p 0)) hp.symm
  have hDetection : (∀ᵐ p : P ∂μ, T p 0 = 0) ↔ y = 0 := by
    constructor
    · intro hz
      apply hDetect.mp
      filter_upwards [hz,hSame] with p hp hq
      exact hq.symm.trans hp
    · intro hy₀
      filter_upwards [hDetect.mpr hy₀,hSame] with p hp hq
      exact hq.trans hp
  run_tac liftM (recordBoundary "SAME_SMOOTH_NATIVE_HARMONIC_AND_CARTAN")
  exact ⟨hScaled,hMem,hCoreT,hHarm,hCartan.congr hCartanRead,
    (integral_congr_ae hCartanRead.symm).trans hCartanZero,hDetection⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameSmoothReferenceCokernelSuppliesHarmonicAndZeroCartanData
