import KnotHolonomy.ProofExecution20261113.OriginalASDActualScalarCokernelHasItsReciprocalWeightAndCartanPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests

universe u v


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1384:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_170db8db95d2_B1384_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
    (∀ y : Y,
      (∀ p : P, u y p = φ p • v y p) ∧
      (fun p : P => coef (u y) p) =ᵐ[μ] (fun p => zeroY y p) ∧
      MemLp (fun p : P => ‖u y p 0‖) 2 μ ∧
      ((∀ᵐ p : P ∂μ, v y p 0 = 0) ↔ y = 0)) ∧
    (∀ (y : Y) (a : Core 2),
      Integrable (fun p : P => inner ℝ (u y p 0) (Nnative a.val.val p)) μ ∧
      (∫ p : P, inner ℝ (u y p 0) (Nnative a.val.val p) ∂μ) = inner ℝ y (Nref (liftCore a))) ∧
    (∀ y : Y,
      Integrable (fun p : P => inner ℝ (v y p 0) (Δref cR p 0)) μ ∧
      (∫ p : P, inner ℝ (v y p 0) (Δref cR p 0) ∂μ) = inner ℝ y (gRef 1)) ∧
    (∀ y : Y, y ∈ LrefExt.rangeᗮ →
      (∀ a : Core 2, Integrable (fun p : P => inner ℝ (u y p 0) (Nnative a.val.val p)) μ ∧
        (∫ p : P, inner ℝ (u y p 0) (Nnative a.val.val p) ∂μ) = 0) ∧
      Integrable (fun p : P => inner ℝ (v y p 0) (Δref cR p 0)) μ ∧
      (∫ p : P, inner ℝ (v y p 0) (Δref cR p 0) ∂μ) = 0)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem mem_orthogonal_range_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : X →L[ℝ] Y) (y : Y) :
    y ∈ T.rangeᗮ ↔ ∀ x, inner ℝ y (T x) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h x
    exact h _ ⟨x,rfl⟩
  · rintro h _ ⟨x,rfl⟩
    exact h x



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_reference_cokernel_supplies_the_same_normalized_weak_equation_and_cartan_test : literalOriginalJudgment.{u,v} := by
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
    X _ _ liftCore readY cR Nref gRef LrefExt hRead hCoreRead hColumn hExt u v
  let b := ASDDomains.coefficientBasis
  obtain ⟨_,_,hPos,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  have hNonzero (p : P) : φ p ≠ 0 := (hPos p).1.ne'
  have hUV (y : Y) (p : P) : u y p = φ p • v y p := by
    change (φ p)⁻¹ • readY y p = φ p • (((φ p)^2)⁻¹ • readY y p)
    rw [smul_smul,pow_two,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (hNonzero p),one_mul]
  have hURead (y : Y) :
      (fun p : P => coef (u y) p) =ᵐ[μ] fun p => zeroY y p := by
    filter_upwards [hRead y] with p hp
    have hValue : coef (u y) p = (φ p)⁻¹ • coef (readY y) p :=
      (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b).map_smul _ _
    rw [hValue,hp,smul_smul,inv_mul_cancel₀ (hNonzero p),one_smul]
  have hNorm (T : Tensor) (p : P) : ‖coef T p‖ = ‖T p 0‖ :=
    original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g p (T p)
  have hUSize (y : Y) : MemLp (fun p : P => ‖u y p 0‖) 2 μ := by
    apply (memLp_congr_ae ?_).mpr (Lp.memLp (zeroY y)).norm
    filter_upwards [hURead y] with p hp
    exact (hNorm (u y) p).symm.trans (congrArg norm hp)
  let pair (y : Y) (T : Tensor) : P → ℝ := fun p => inner ℝ (v y p 0) (T p 0)


  have hCoefInner (T W : Tensor) (p : P) :
      inner ℝ (coef T p) (coef W p) = inner ℝ (T p 0) (W p 0) := by
    let I := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b
    calc
      _ = inner ℝ (I (T p 0)) (I (W p 0)) := by
        rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_unique]
        apply Finset.sum_congr rfl
        intro i hi
        apply congrArg₂ (inner ℝ)
        all_goals
          change CovariantSobolev.metricFiberCoefficient ad (V := Adj) b p (_ : Adj p) i =
            CovariantSobolev.metricFiberCoefficient ad (V := Adj) b p (_ : Adj p) i
          apply congrArg (fun w : Adj p => CovariantSobolev.metricFiberCoefficient ad b p w i)
          apply congrArg
          exact Subsingleton.elim _ _
      _ = _ := I.inner_map_map _ _
  have hHilbertPair (y z : Y) :
      inner ℝ y z = ∫ p : P, inner ℝ (zeroY y p) (zeroY z p) ∂μ := by
    change inner ℝ y.val z.val = _
    rw [PiLp.inner_apply]
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide,Finset.sum_singleton]
    exact L2.inner_def (𝕜 := ℝ) (zeroY y) (zeroY z)
  have hVread (y : Y) : (fun p : P => coef (v y) p) =ᵐ[μ]
      fun p => (φ p)⁻¹ • zeroY y p := by
    filter_upwards [hRead y] with p hp
    have hValue : coef (v y) p = ((φ p)^2)⁻¹ • coef (readY y) p :=
      (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b).map_smul _ _
    rw [hValue,hp]
    have he : ((φ p)^2)⁻¹ * φ p = (φ p)⁻¹ := by
      rw [pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (hNonzero p),mul_one]
    apply PiLp.ext
    intro i
    change ((φ p)^2)⁻¹ * (φ p * (zeroY y p).ofLp i) = (φ p)⁻¹ * (zeroY y p).ofLp i
    rw [← mul_assoc,he]
  have hPairRead (y z : Y) (T : Tensor)
      (hT : ∀ᵐ p : P ∂μ, readY z p 0 = T p 0) :
      Integrable (pair y T) μ ∧ (∫ p : P, pair y T p ∂μ) = inner ℝ y z := by
    have hCoefT : (fun p : P => coef T p) =ᵐ[μ] fun p => φ p • zeroY z p := by
      filter_upwards [hT,hRead z] with p hp hpCoef
      have he : T p = readY z p := by
        apply ContinuousMultilinearMap.ext
        intro args
        have hargs : args = 0 := Subsingleton.elim _ _
        rw [hargs]
        exact hp.symm
      change (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b) (T p) = _
      rw [he]
      exact hpCoef
    have hEq : pair y T =ᵐ[μ] (fun p : P => inner ℝ (zeroY y p) (zeroY z p)) := by
      filter_upwards [hVread y,hCoefT] with p hpDual hpT
      calc
        pair y T p = inner ℝ (coef (v y) p) (coef T p) := (hCoefInner (v y) T p).symm
        _ = _ := by
          rw [hpDual,hpT]
          let I := CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0
          change (∑ i : I, inner ℝ ((φ p)⁻¹ * (zeroY y p).ofLp i) (φ p * (zeroY z p).ofLp i)) =
            ∑ i : I, inner ℝ ((zeroY y p).ofLp i) ((zeroY z p).ofLp i)
          apply Finset.sum_congr rfl
          intro i hi
          let a := (zeroY y p).ofLp i
          let d := (zeroY z p).ofLp i
          change inner ℝ ((φ p)⁻¹ * a) (φ p * d) = inner ℝ a d
          simp only [Real.inner_apply]
          calc
            _ = ((φ p)⁻¹ * φ p) * (a * d) := by ring
            _ = _ := by rw [inv_mul_cancel₀ (hNonzero p),one_mul]
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) (zeroY y) (zeroY z)).congr hEq.symm,
      (integral_congr_ae hEq).trans (hHilbertPair y z).symm⟩
  have hCartan (y : Y) : Integrable (pair y (Δref cR)) μ ∧
      (∫ p : P, pair y (Δref cR) p ∂μ) = inner ℝ y (gRef 1) :=
    hPairRead y (gRef 1) (Δref cR) (by simpa only [one_smul] using hColumn (1 : ℝ))

  run_tac liftM (recordBoundary "ACTUAL_NORMALIZED_ZERO_READ_AND_RECIPROCAL_HILBERT_PAIRING")
  have hZeroComp : zeroY (0 : Y) = (0 : Lp Z 2 μ) := rfl
  have hDetect (y : Y) : (∀ᵐ p : P ∂μ, v y p 0 = 0) ↔ y = 0 := by
    constructor
    · intro h
      have hComp : zeroY y = (0 : Lp Z 2 μ) := by
        apply Lp.ext
        filter_upwards [h,hVread y,Lp.coeFn_zero (E := Z) (p := 2) (μ := μ)] with p hp hr h0
        have hn : ‖coef (v y) p‖ = 0 := (hNorm (v y) p).trans (by rw [hp,norm_zero])
        have hcoef : coef (v y) p = 0 := norm_eq_zero.mp hn
        have hsmul : (φ p)⁻¹ • zeroY y p = 0 := hr.symm.trans hcoef
        exact ((smul_eq_zero.mp hsmul).resolve_left (inv_ne_zero (hNonzero p))).trans h0.symm
      apply Subtype.ext
      apply PiLp.ext
      intro i
      change Fin 1 at i
      have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
      subst i
      exact hComp.trans hZeroComp.symm
    · rintro rfl
      have h0 : (fun p : P => zeroY (0 : Y) p) =ᵐ[μ] (0 : P → Z) := by
        rw [hZeroComp]
        exact Lp.coeFn_zero Z 2 μ
      filter_upwards [hVread (0 : Y),h0] with p hp hz
      change zeroY (0 : Y) p = (0 : Z) at hz
      have hcoef : coef (v 0) p = 0 :=
        hp.trans ((congrArg ((φ p)⁻¹ • ·) hz).trans (smul_zero _))
      have hn : ‖v (0 : Y) p 0‖ = 0 := (hNorm (v 0) p).symm.trans (by rw [hcoef,norm_zero])
      exact norm_eq_zero.mp hn
  have hCorePair (y : Y) (a : Core 2) :
      Integrable (fun p : P => inner ℝ (u y p 0) (Nnative a.val.val p)) μ ∧
      (∫ p : P, inner ℝ (u y p 0) (Nnative a.val.val p) ∂μ) = inner ℝ y (Nref (liftCore a)) := by
    let T := Δref (fun q => φ q • a.val.val q)
    have hPair := hPairRead y (Nref (liftCore a)) T (hCoreRead a)
    have hId : (fun p : P => inner ℝ (u y p 0) (Nnative a.val.val p)) =ᵐ[μ] pair y T := by
      apply Eventually.of_forall
      intro p
      have hAt : u y p 0 = φ p • v y p 0 :=
        congrArg (fun W => W 0) (hUV y p)
      change inner ℝ (u y p 0) ((φ p)⁻¹ • T p 0) = inner ℝ (v y p 0) (T p 0)
      rw [hAt,real_inner_smul_left,real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (hNonzero p),one_mul]
    exact ⟨hPair.1.congr hId.symm, (integral_congr_ae hId).trans hPair.2⟩
  run_tac liftM (recordBoundary "LITERAL_NORMALIZED_CORE_AND_CARTAN_TESTS")
  refine ⟨fun y => ⟨hUV y,hURead y,hUSize y,hDetect y⟩,hCorePair,hCartan,?_⟩
  intro y hy
  have ho := (mem_orthogonal_range_iff LrefExt y).mp hy
  have hCoreZero (a : Core 2) : inner ℝ y (Nref (liftCore a)) = 0 := by
    have he := ho (WithLp.toLp 2 (liftCore a,(0 : ℝ)))
    rw [hExt] at he
    change inner ℝ y (Nref (liftCore a) + gRef 0) = 0 at he
    simpa only [map_zero,add_zero] using he
  have hCartanZero : inner ℝ y (gRef 1) = 0 := by
    have he := ho (WithLp.toLp 2 ((0 : X),(1 : ℝ)))
    rw [hExt] at he
    change inner ℝ y (Nref 0 + gRef 1) = 0 at he
    simpa only [map_zero,zero_add] using he
  exact ⟨fun a => ⟨(hCorePair y a).1,(hCorePair y a).2.trans (hCoreZero a)⟩,
    (hCartan y).1,(hCartan y).2.trans hCartanZero⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_reference_cokernel_supplies_the_same_normalized_weak_equation_and_cartan_test

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests
