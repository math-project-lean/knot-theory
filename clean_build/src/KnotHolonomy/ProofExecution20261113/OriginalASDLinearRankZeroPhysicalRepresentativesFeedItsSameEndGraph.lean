import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarReadHasItsActualFirstWeakTimeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedReferenceEndHasTheSamePhysicalFourierCutoffGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1332:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1332_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_13ddb17c0949_B1332_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev ZeroIndex := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0

private def zeroIndex : Fin ASDDomains.coefficientDimension ≃ ZeroIndex where
  toFun i := (Fin.elim0, i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,i⟩
    refine Prod.ext ?_ rfl
    funext j
    exact Fin.elim0 j

private def zeroCoordinates :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ZeroIndex :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ zeroIndex

private theorem zeroCoordinates_apply
    (v : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) (i : ZeroIndex) :
    zeroCoordinates v i = v i.2 := rfl

private theorem linear_representatives {P Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (μ : Measure P) :
    ∃ Rep : Lp Z 2 μ →ₗ[ℝ] (P → Z),
      ∀ f : Lp Z 2 μ, MemLp (Rep f) 2 μ ∧ (Rep f : P → Z) =ᵐ[μ] fun p => f p := by
  let domain : Submodule ℝ (P → Z) :=
    { carrier := {f | MemLp f 2 μ}
      zero_mem' := MemLp.zero
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c _ hf => hf.const_smul c }
  let quotient : domain →ₗ[ℝ] Lp Z 2 μ :=
    { toFun := fun f => f.property.toLp f.val
      map_add' := fun f g => MemLp.toLp_add f.property g.property
      map_smul' := fun c f => MemLp.toLp_const_smul c f.property }
  have hOnto : Surjective quotient := by
    intro f
    refine ⟨⟨fun p => f p, Lp.memLp f⟩, ?_⟩
    exact Lp.ext (Lp.memLp f).coeFn_toLp
  obtain ⟨lr,hlr⟩ := quotient.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hOnto)
  let Rep := domain.subtype.comp lr
  refine ⟨Rep, ?_⟩
  intro f
  have hValue : quotient (lr f) = f := DFunLike.congr_fun hlr f
  change MemLp (lr f).val 2 μ ∧ (lr f).val =ᵐ[μ] fun p => f p
  exact ⟨(lr f).property, ((lr f).property.coeFn_toLp).symm.trans
    (EventuallyEq.of_eq (congrArg (fun h : Lp Z 2 μ => (fun p => h p)) hValue))⟩

run_cmd recordBoundary "LINEAR_REPRESENTATIVE_SPLITS_ACTUAL_LP"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice :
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
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let H := Lp Z 2 μ;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let read := fun (a : Tensor) (p : P) =>
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a p;
  let Sob := fun k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k;
  let z0 := fun (k : ℕ) (a : Sob k) =>
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 k a;
  ∃ (Rep : H →ₗ[ℝ] (P → Z)) (Phys : H → Tensor),
    (∀ f : H, MemLp (Rep f) 2 μ ∧ (Rep f : P → Z) =ᵐ[μ] fun p => f p) ∧
    (∀ (f h : H) (r : ℝ), Phys (f + r • h) = Phys f + r • Phys h) ∧
    (∀ f : H, ∀ p : P, read (Phys f) p = S.weight p • Rep f p) ∧
    ∀ (k : ℕ) (a : Sob k),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k S.weight a (Phys (z0 k a)) := by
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
  intro E J g Aref Dref b ad μ Z H Tensor read Sob z0
  obtain ⟨Rep,hRep⟩ := linear_representatives (Z := Z) (μ : Measure P)
  let Adj := ASDAdjoint.Fiber E
  let fiber (p : P) : Adj p →ₗᵢ[ℝ] Z :=
    zeroCoordinates.toLinearIsometry.comp (CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b)
  have hOnto (p : P) : Surjective (fiber p) := by
    let reference : Adj p ≃ₗᵢ[ℝ] Z :=
      ((AdjointUnitaryFrame.frameIsometry E J p p (mem_baseSet_trivializationAt ad Adj p)).trans
        (stdOrthonormalBasis ℝ ad).repr).trans zeroCoordinates
    let f : Z →ₗᵢ[ℝ] Z := (fiber p).comp reference.symm.toLinearIsometry
    have hf : Surjective f := LinearMap.injective_iff_surjective.mp f.injective
    intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨reference.symm x,hx⟩
  let fiberEquiv (p : P) : Adj p ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.ofSurjective (fiber p) (hOnto p)
  let Phys (f : H) : Tensor := fun p =>
    ContinuousMultilinearMap.uncurry0 ℝ (Model 4)
      (S.weight p • (fiberEquiv p).symm (Rep f p))
  have hPoint (f : H) (p : P) : read (Phys f) p = S.weight p • Rep f p := by
    have hF : fiber p (S.weight p • (fiberEquiv p).symm (Rep f p)) = S.weight p • Rep f p := by
      rw [map_smul]
      exact congrArg (S.weight p • ·) ((fiberEquiv p).apply_symm_apply (Rep f p))
    have hRead : read (Phys f) p = fiber p (S.weight p • (fiberEquiv p).symm (Rep f p)) := by
      apply PiLp.ext
      intro i
      let w := S.weight p • (fiberEquiv p).symm (Rep f p)
      change 1 * CovariantSobolev.metricFiberCoefficient ad b p w i.2 =
        zeroCoordinates (CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b w) i
      rw [zeroCoordinates_apply,one_mul]
      rfl
    exact hRead.trans hF
  run_tac liftM (recordBoundary "EXACT_RANK_ZERO_FIBRE_INVERSE")
  refine ⟨Rep,Phys,hRep,?_,hPoint,?_⟩
  · intro f h r
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change S.weight p • (fiberEquiv p).symm (Rep (f + r • h) p) =
      S.weight p • (fiberEquiv p).symm (Rep f p) + r • (S.weight p • (fiberEquiv p).symm (Rep h p))
    rw [Rep.map_add, Rep.map_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add, smul_comm]
  · intro k a
    change (fun p : P => read (Phys (z0 k a)) p) =ᵐ[μ] fun p => S.weight p • (z0 k a) p
    exact ((hRep (z0 k a)).2).mono fun p hp => (hPoint (z0 k a) p).trans (congrArg (S.weight p • ·) hp)

run_cmd recordBoundary "EXACT_LINEAR_PHYSICAL_REALIZATION_OF_ALL_ORDERS"

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph
