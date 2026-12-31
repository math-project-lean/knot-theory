import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff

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

-- Exact B1050 pure coordinate read.
elab "nativeScalarJets1050" : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "actual_scalar_zero_and_first_jet_coordinates")

namespace KnotHolonomy.ProofExecution20261113.OriginalASDZeroGradientGivesActualParallelScalar

universe u

open CovariantSobolev PhysicalTangentMetric

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1070:{stage}:NOT_PASS"
  err.flush

run_cmd recordBoundary "EXACT_B1035_AND_B1050"

private theorem locally_constant_of_zero_native_derivative
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (f : M → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
    (hzero : ∀ (q : M) (v : TangentSpace (𝓡 4) q), mvfderiv (𝓡 4) f q v = 0)
    (q : M) : f =ᶠ[𝓝 q] (fun _ => f q) := by
  let e := extChartAt (𝓡 4) q
  have hsource : q ∈ e.source := mem_extChartAt_source q
  have htarget : IsOpen e.target := isOpen_extChartAt_target q
  have hx : e q ∈ e.target := e.map_source hsource
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp htarget (e q) hx
  let F : Model 4 → ℝ := f ∘ e.symm
  have hDiff (x : Model 4) (hx' : x ∈ Metric.ball (e q) a) :
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) e.symm x :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := q) x (hball hx')).mdifferentiableAt
      (htarget.mem_nhds (hball hx'))
  have hd : DifferentiableOn ℝ F (Metric.ball (e q) a) := by
    intro x hx'
    exact ((hf.mdifferentiableAt (by simp)).comp x (hDiff x hx')).differentiableAt.differentiableWithinAt
  have hz (x : Model 4) (hx' : x ∈ Metric.ball (e q) a) :
      fderivWithin ℝ F (Metric.ball (e q) a) x = 0 := by
    have hf' : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f (e.symm x) :=
      hf.mdifferentiableAt (by simp)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx']
    have hF : mvfderiv 𝓘(ℝ, Model 4) F x = 0 := by
      change mvfderiv 𝓘(ℝ, Model 4) (f ∘ e.symm) x = 0
      rw [mvfderiv_comp x hf' (hDiff x hx')]
      ext v
      exact hzero (e.symm x) _
    ext v
    have h := DFunLike.congr_fun hF
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, zero_apply] at h
    change (fderiv ℝ F x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = 0 at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  have hpre : ∀ᶠ p in 𝓝 q, e p ∈ Metric.ball (e q) a :=
    (continuousAt_extChartAt (I := 𝓡 4) q).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ha))
  filter_upwards [hpre, (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hsource] with p hp hp'
  have heq := (convex_ball (e q) a).is_const_of_fderivWithin_eq_zero hd hz hp
    (Metric.mem_ball_self ha)
  simpa only [F, Function.comp_apply, e.left_inv hp', e.left_inv hsource] using heq

run_cmd recordBoundary "LOCAL_ZERO_FROM_OPEN_POSITIVE_MEASURE"

set_option linter.style.haveILetI false in
theorem the_same_native_scalar_with_ae_zero_gradient_is_parallel_and_has_locally_constant_norm :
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
  Measure.IsOpenPosMeasure μ →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    ∀ (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ad T →
      (∀ᵐ p ∂μ, grad T p = 0) →
      (∀ (q : P) (v : TangentSpace (𝓡 4) q), DA.val (fun p => T p 0) q v = 0) ∧
      ∀ q : P, (fun p : P => ‖T p 0‖ ^ 2) =ᶠ[𝓝 q] (fun _ => ‖T q 0‖ ^ 2) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro g μ hOpen A DA ad β r iso grad T hT hAe
  letI : Measure.IsOpenPosMeasure μ := hOpen
  let σ : ASDAdjoint.Section E := fun p => T p 0
  have hAeNative : ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, DA.val σ p v = 0 := by
    filter_upwards [hAe] with p hp
    have hJet : weightedJet ad g DA.val β (fun _ => 1) T 1 p = 0 :=
      iso.injective (hp.trans iso.map_zero.symm)
    have hRead := (nativeScalarJets1050 E J g DA.val T p).2
    let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
    have hFrame (i : Fin 4) : DA.val σ p (metricFrame g p i) = 0 := by
      apply R.injective
      rw [R.map_zero]
      apply PiLp.ext
      intro j
      let index : JetIndex (n := 4) (r := r) 0 1 := (fun _ => i, j)
      have h := hRead index
      rw [hJet] at h
      exact h.symm
    let b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p) :=
      (CFCMetricReadout.originalMetricONB g p).toBasis.map (PhysicalTangent.toNative g p)
    have hb (i : Fin 4) : b i = metricFrame g p i := by
      change PhysicalTangent.toNative g p (CFCMetricReadout.originalMetricONB g p i) = _
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g p) i]
      exact (PhysicalTangent.toNative g p).apply_symm_apply _
    have hMap : (DA.val σ p).toLinearMap = 0 := by
      apply b.ext
      intro i
      change DA.val σ p (b i) = 0
      rw [hb i]
      exact hFrame i
    intro v
    exact DFunLike.congr_fun hMap v
  let Z := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT 1
  have hZ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A.val.val DA T hT 1
  have hValue (p : P) (v : TangentSpace (𝓡 4) p) : Z p (fun _ => v) = DA.val σ p v := by
    change AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT p (fun _ => v) = _
    rw [congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g DA.val T hT p)
      (fun _ => v)]
    exact original_adjoint_scalar_first_native_jet_value E J g DA.val T p v
  have hParallel (q : P) (v : TangentSpace (𝓡 4) q) : DA.val σ q v = 0 := by
    let X : (p : P) → TangentSpace (𝓡 4) p := FiberBundle.extend (Model 4) v
    have hXq : X q = v := FiberBundle.extend_apply_self _ _
    obtain ⟨W, hWq, hW⟩ :=
      FiberBundle.exists_contMDiffOn_extend (𝓡 4) (k := ∞) (Model 4) v
    obtain ⟨U, hUW, hU, hUq⟩ := mem_nhds_iff.mp hWq
    let e := trivializationAt ad (ASDAdjoint.Fiber E) q
    let V := U ∩ e.baseSet
    have hV : IsOpen V := hU.inter e.open_baseSet
    have hVq : q ∈ V := ⟨hUq, mem_baseSet_trivializationAt _ _ q⟩
    let S₁ (p : P) : TotalSpace ad (ASDAdjoint.Fiber E) := ⟨p, Z p (fun _ => X p)⟩
    let read (p : P) : ad := (e (S₁ p)).2
    have hS₁ : ContinuousOn S₁ V :=
      (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J Z hZ V hV
        (fun _ => X) (fun _ => hW.mono (fun _ hp => hUW hp.1))).continuousOn
    have hRead : ContinuousOn read V :=
      (e.continuousOn_toFun.comp hS₁ (fun p hp => e.mem_source.mpr hp.2)).snd
    have hReadEq (p : P) (hp : p ∈ V) :
        read p = e.continuousLinearEquivAt ℝ p hp.2 (DA.val σ p (X p)) := by
      change (e (S₁ p)).2 = _
      rw [← hValue p (X p)]
      rfl
    by_contra hne
    have hne' : read q ≠ 0 := by
      rw [hReadEq q hVq, hXq]
      exact fun hz => hne ((e.continuousLinearEquivAt ℝ q hVq.2).injective
        (hz.trans (map_zero _).symm))
    have hNear : {p : P | ¬ ∀ w : TangentSpace (𝓡 4) p, DA.val σ p w = 0} ∈ 𝓝 q := by
      have hNZ : ∀ᶠ p in 𝓝 q, read p ∈ ({0} : Set ad)ᶜ :=
        ((hRead q hVq).continuousAt (hV.mem_nhds hVq)).preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne'))
      filter_upwards [hNZ, hV.mem_nhds hVq] with p hp hpV
      intro h
      exact hp (show read p = 0 by rw [hReadEq p hpV, h (X p), map_zero])
    exact (Measure.measure_pos_of_mem_nhds μ hNear).ne' (ae_iff.mp hAeNative)
  refine ⟨hParallel, ?_⟩
  have hσ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  obtain ⟨hPair, hDPair⟩ :=
    OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct.same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
      S A DA σ σ hσ hσ
  have hNorm : (fun p => inner ℝ (σ p) (σ p)) = fun p => ‖T p 0‖ ^ 2 :=
    funext fun p => real_inner_self_eq_norm_sq (σ p)
  rw [hNorm] at hPair hDPair
  exact locally_constant_of_zero_native_derivative _ hPair
    (fun p v => by rw [hDPair p v, hParallel p v, inner_zero_left, inner_zero_right, zero_add])

run_cmd recordBoundary "NATIVE_PARALLELISM_AND_LOCAL_CONSTANT_SQUARED_NORM"

end KnotHolonomy.ProofExecution20261113.OriginalASDZeroGradientGivesActualParallelScalar
