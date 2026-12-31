import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2CutoffIsTheSameActualCoverProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquarePartitionAssemblesTheSameNativeParametrix

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1196:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def nativeCoreLinearName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- The frozen core addition keeps the native orbifold condition and all finite norms.
-- Its jet identity is proved there using additivity of the same weighted covariant jets.
local macro "nativeCoreAdd" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "core_add"))
local macro "nativeCoreJetAdd" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "jetMap_add"))

run_cmd recordBoundary "ACTUAL_CORE_ADDITIVITY_AVAILABLE"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem same_original_physical_square_partition_assembles_the_actual_native_left_and_right_defects :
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
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
  ∀ (ι : Type v) [Fintype ι] (χ : ι → P → ℝ),
    (∀ q : P, ∑ i : ι, (χ i q)^2 = 1) →
    let Represents := fun (k : ℕ) (X : Submodule ℝ (Jet k)) (Cut : ι → X →L[ℝ] X) =>
      ∀ (i : ι) (a : Core k) (x : X), x.val = coreJet k a →
        ∃ b : Core k, b.val.val = (fun q : P => (χ i q)^2 • a.val.val q) ∧
          (Cut i x).val = coreJet k b;
    (∀ (k : ℕ) (X : Submodule ℝ (Jet k)), (X : Set (Jet k)) = Native k →
      ∀ Cut : ι → X →L[ℝ] X, Represents k X Cut →
        (∑ i : ι, Cut i) = ContinuousLinearMap.id ℝ X) ∧
    ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
      (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
      ∀ (N0 : X →L[ℝ] Y) (CutX : ι → X →L[ℝ] X) (CutY : ι → Y →L[ℝ] Y),
        Represents 2 X CutX → Represents 0 Y CutY →
        ∀ (B : ι → Y →L[ℝ] X) (ErrX : ι → X →L[ℝ] X) (ErrY : ι → Y →L[ℝ] Y),
          (∀ i, CutX i - (B i).comp N0 = ErrX i ∧ IsCompactOperator (ErrX i)) →
          (∀ i, CutY i - N0.comp (B i) = ErrY i ∧ IsCompactOperator (ErrY i)) →
          let W := ∑ i : ι, B i;
          (ContinuousLinearMap.id ℝ X - W.comp N0 = ∑ i : ι, ErrX i) ∧
          (ContinuousLinearMap.id ℝ Y - N0.comp W = ∑ i : ι, ErrY i) ∧
          IsCompactOperator (ContinuousLinearMap.id ℝ X - W.comp N0 : X →L[ℝ] X) ∧
          IsCompactOperator (ContinuousLinearMap.id ℝ Y - N0.comp W : Y →L[ℝ] Y) := by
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
  intro E J g Aref Dref μ Core Native Jet coreJet ι _ χ hχ Represents
  have hPartition (k : ℕ) (X : Submodule ℝ (Jet k)) (hX : (X : Set (Jet k)) = Native k)
      (Cut : ι → X →L[ℝ] X) (hCut : Represents k X Cut) :
      (∑ i : ι, Cut i) = ContinuousLinearMap.id ℝ X := by
    let onCore (a : Core k) : X := ⟨coreJet k a, by
      change coreJet k a ∈ (X : Set (Jet k))
      rw [hX]
      exact subset_closure ⟨a,rfl⟩⟩
    have hDense : DenseRange onCore := by
      intro x
      apply closure_subtype.mpr
      rw [← Set.range_comp]
      change x.val ∈ Native k
      rw [← hX]
      exact x.property
    have hzero : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 0 := by
      intro s
      refine ⟨0, contDiffOn_const, ?_, ?_⟩
      · intro z w
        simp only [Pi.zero_apply, zero_apply, map_zero]
      · intro m z hz w
        simp only [Pi.zero_apply, zero_apply, map_zero]
    let z0 : Core k := ⟨CovariantSobolev.zeroCore (n := 4) ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis μ (fun _ => 1) 0 k, hzero⟩
    have hz0Jet : coreJet k z0 = 0 :=
      CovariantSobolev.jetLpMap_zero (n := 4) ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis μ (fun _ => 1) 0 k
    have hCoreSum (b : ι → Core k) (s : Finset ι) :
        ∃ z : Core k, z.val.val = ∑ i ∈ s, (b i).val.val ∧
          coreJet k z = ∑ i ∈ s, coreJet k (b i) := by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨z0, ?_, ?_⟩
        · simp only [Finset.sum_empty]
          rfl
        · simpa only [Finset.sum_empty] using hz0Jet
      | @insert i s hi ih =>
        obtain ⟨z,hz,hzJet⟩ := ih
        let t : Core k := nativeCoreAdd E J S.atlas g μ Aref Dref 0 k (b i) z
        refine ⟨t, ?_, ?_⟩
        · change (b i).val.val + z.val.val = _
          rw [hz, Finset.sum_insert hi]
        · rw [Finset.sum_insert hi, ← hzJet]
          exact nativeCoreJetAdd E J S.atlas g μ Aref Dref 0 k (b i) z
    have hOnCore (a : Core k) : (∑ i : ι, Cut i) (onCore a) = onCore a := by
      choose b hb hcb using fun i : ι => hCut i a (onCore a) rfl
      have hPhysical : (∑ i : ι, (b i).val.val) = a.val.val := by
        funext q
        have hRead (i : ι) : (b i).val.val q = (χ i q)^2 • a.val.val q := congrFun (hb i) q
        rw [Finset.sum_apply]
        simp_rw [hRead]
        rw [← Finset.sum_smul, hχ q, one_smul]
      obtain ⟨z,hz,hzJet⟩ := hCoreSum b Finset.univ
      have hza : z = a := by
        apply Subtype.ext
        exact Subtype.ext (hz.trans hPhysical)
      apply Subtype.ext
      change X.subtype ((∑ i : ι, Cut i) (onCore a)) = coreJet k a
      simp only [sum_apply, map_sum, Submodule.subtype_apply, hcb]
      exact hza ▸ hzJet.symm
    let total : X →L[ℝ] X := ∑ i : ι, Cut i
    apply ContinuousLinearMap.ext
    have hTotal : (fun x : X => total x) = fun x => x :=
      hDense.equalizer total.continuous continuous_id (funext hOnCore)
    exact congrFun hTotal
  run_tac liftM (recordBoundary "SAME_PHYSICAL_SQUARE_SUM_ON_BOTH_NATIVE_SPACES")
  refine ⟨hPartition, ?_⟩
  intro X Y hX hY N0 CutX CutY hCutX hCutY B ErrX ErrY hErrX hErrY W
  have hLeft : ContinuousLinearMap.id ℝ X - W.comp N0 = ∑ i : ι, ErrX i := calc
    _ = (∑ i : ι, CutX i) - ∑ i : ι, (B i).comp N0 := by
      change ContinuousLinearMap.id ℝ X - (∑ i : ι, B i).comp N0 = _
      rw [hPartition 2 X hX CutX hCutX, ContinuousLinearMap.finsetSum_comp]
    _ = ∑ i : ι, (CutX i - (B i).comp N0) := by rw [Finset.sum_sub_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => (hErrX i).1)
  have hRight : ContinuousLinearMap.id ℝ Y - N0.comp W = ∑ i : ι, ErrY i := calc
    _ = (∑ i : ι, CutY i) - ∑ i : ι, N0.comp (B i) := by
      change ContinuousLinearMap.id ℝ Y - N0.comp (∑ i : ι, B i) = _
      rw [hPartition 0 Y hY CutY hCutY, ContinuousLinearMap.comp_finsetSum]
    _ = ∑ i : ι, (CutY i - N0.comp (B i)) := by rw [Finset.sum_sub_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => (hErrY i).1)
  refine ⟨hLeft, hRight, ?_, ?_⟩
  · rw [hLeft]
    change (∑ i : ι, ErrX i) ∈ compactOperator (RingHom.id ℝ) X X
    exact (compactOperator (RingHom.id ℝ) X X).sum_mem (fun i _ => (hErrX i).2)
  · rw [hRight]
    change (∑ i : ι, ErrY i) ∈ compactOperator (RingHom.id ℝ) Y Y
    exact (compactOperator (RingHom.id ℝ) Y Y).sum_mem (fun i _ => (hErrY i).2)

run_cmd recordBoundary "SAME_ACTUAL_TWO_COMPACT_DEFECT_SUMS"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquarePartitionAssemblesTheSameNativeParametrix
