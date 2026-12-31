import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFredholmAndHarmonicGraphHasTheActualClosedRangeInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDSameExtendedReferenceLaplacianHasTrivialKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceIndexZeroSuppliesTheSameFullWeightedScalarInverse

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1395:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4b72c6d27826_B1395_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


theorem the_actual_reference_cokernel_vanishing_supplies_the_full_original_weighted_closed_range_inverse :
∀ (X Y : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
  let D := WithLp 2 (X × ℝ);
  ∀ (L LrefExt : D →L[ℝ] Y),
    L.IsFredholm → LrefExt.IsFredholm → L.index = LrefExt.index →
    Function.Injective L → Function.Injective LrefExt →
    (∀ y : Y, y ∈ LrefExt.rangeᗮ → y = 0) →
  ∀ (R : D ≃L[ℝ] L.range),
    (∀ x : D, (R x : Y) = L x) →
    (∀ y : L.range, L (R.symm y) = y.val) →
    (∃ C > (0 : ℝ), ∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖) →
    LrefExt.range = ⊤ ∧ LrefExt.index = 0 ∧ L.index = 0 ∧ L.rangeᗮ = ⊥ ∧ L.range = ⊤ ∧
    ∃ Rfull : D ≃L[ℝ] Y,
      (∀ x : D, Rfull x = L x) ∧
      (∀ y : L.range, Rfull.symm y.val = R.symm y) ∧
      (∀ y : Y, L (Rfull.symm y) = y) ∧
      L.comp Rfull.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y ∧
      Rfull.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ D ∧
      ∃ C > (0 : ℝ), ∀ y : Y, ‖Rfull.symm y‖ ≤ C * ‖y‖ := by
  intro X Y _ _ _ _ _ _ D L LrefExt hFredholm hRefFredholm hIndex hInjective hRefInjective
    hNoRefCokernel R _hForward hInverse hBound
  let : CompleteSpace LrefExt.range := hRefFredholm.isClosed_range.completeSpace_coe
  have hRefOrthogonal : LrefExt.rangeᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr hNoRefCokernel
  have hRefTop : LrefExt.range = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hRefOrthogonal
  have hRefIndexZero : LrefExt.index = 0 :=
    LinearMap.index_of_bijective ⟨hRefInjective, LinearMap.range_eq_top.mp hRefTop⟩
  have hIndexZero : L.index = 0 := hIndex.trans hRefIndexZero
  have hIndexFormula : L.index = -(Module.finrank ℝ (Y ⧸ L.range) : ℤ) :=
    LinearMap.index_of_injective hInjective
  have hCokerDim : Module.finrank ℝ (Y ⧸ L.range) = 0 := by
    omega
  let : Module.Finite ℝ (Y ⧸ L.range) := hFredholm.finite_coker
  let : Subsingleton (Y ⧸ L.range) := Module.finrank_zero_iff.mp hCokerDim
  have hTop : L.range = ⊤ := by
    apply top_unique
    intro y _
    exact (Submodule.Quotient.mk_eq_zero (p := L.range)).mp (Subsingleton.elim _ _)
  have hOrthogonal : L.rangeᗮ = ⊥ := by
    rw [hTop, Submodule.top_orthogonal_eq_bot]
  let Rfull := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hInjective) hTop
  have hFull (x : D) : Rfull x = L x := rfl
  have hFullInv (y : Y) : L (Rfull.symm y) = y :=
    (hFull (Rfull.symm y)).symm.trans (Rfull.apply_symm_apply y)
  have hSame (y : L.range) : Rfull.symm y.val = R.symm y :=
    hInjective ((hFullInv y.val).trans (hInverse y).symm)
  refine ⟨hRefTop, hRefIndexZero, hIndexZero, hOrthogonal, hTop, Rfull, hFull, hSame, hFullInv,
    ContinuousLinearMap.ext hFullInv, ContinuousLinearMap.ext ?_, ?_⟩
  · intro x
    exact (congrArg Rfull.symm (hFull x).symm).trans (Rfull.symm_apply_apply x)
  · obtain ⟨C, hC, hBound⟩ := hBound
    refine ⟨C, hC, fun y => ?_⟩
    have hy : y ∈ L.range := by
      rw [hTop]
      exact Submodule.mem_top
    let yRange : L.range := ⟨y, hy⟩
    exact (congrArg norm (hSame yRange)).le.trans (hBound yRange)

run_cmd recordBoundary "REFERENCE_INDEX_ZERO_AND_THE_SAME_BOUNDED_FULL_WEIGHTED_INVERSE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceIndexZeroSuppliesTheSameFullWeightedScalarInverse
