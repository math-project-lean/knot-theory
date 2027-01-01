import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetRangeApproximation
import Mathlib.Analysis.Normed.Operator.Banach

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY until matching complete kernel-on receipts exist.

The corrected genuine smooth RHS approximation lifts to solutions in
the SAME low pair space, converging to any specified low solution. Only
a controlled nonlinear right inverse on the closed range is used, on
the small RHS differences. No bounded linear right inverse, orthogonal
choice of solutions, high source regularity or high-core admission is
assumed. The correction constant is chosen before the target/solution.

Closed range and finite cokernel are intermediate actual pair results
to be supplied by their separate proofs, not new final-contract inputs.
This theorem ends at a low solution sequence, not a physical high lift.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261030.ActualGenuineTargetLowSolutionSequence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation

private theorem lowSolutionSequence_of_rangeSequence
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y) (hclosed : IsClosed (B.range : Set Y))
    (J : Z →L[ℝ] Y) (core : Set Z)
    (happrox : ∀ y : Z, J y ∈ B.range →
      ∃ a : ℕ → Z, (∀ n, a n ∈ core) ∧ (∀ n, J (a n) ∈ B.range) ∧
        Tendsto a atTop (𝓝 y)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y : Z) (x : X), B x = J y →
        ∃ (a : ℕ → Z) (b : ℕ → X),
          (∀ n, a n ∈ core) ∧ (∀ n, B (b n) = J (a n)) ∧
          Tendsto a atTop (𝓝 y) ∧ Tendsto b atTop (𝓝 x) ∧
          ∀ n, ‖b n-x‖ ≤ C*‖J (a n-y)‖ := by
  letI : CompleteSpace B.range := hclosed.completeSpace_coe
  have hsurj : B.rangeRestrict.range = ⊤ :=
    LinearMap.range_eq_top.mpr B.toLinearMap.surjective_rangeRestrict
  obtain ⟨R,hRpos⟩ := B.rangeRestrict.exists_nonlinearRightInverse_of_surjective hsurj
  refine ⟨R.nnnorm,by exact_mod_cast hRpos,?_⟩
  intro y x hout
  have hy : J y ∈ B.range := ⟨x,hout⟩
  obtain ⟨a,ha,har,hay⟩ := happrox y hy
  let w : ℕ → B.range := fun n => ⟨J (a n)-J y,B.range.sub_mem (har n) hy⟩
  let b : ℕ → X := fun n => x+R (w n)
  have hw : Tendsto w atTop (𝓝 (0 : B.range)) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => J (a n)-J y) atTop (𝓝 0)
    simpa only [Function.comp_def,sub_self] using
      ((J.continuous.tendsto y).comp hay).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => J y) atTop (𝓝 (J y)))
  have hRzero : Tendsto (fun n => R (w n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => R.bound (w n))
    simpa only [norm_zero,mul_zero] using
      (tendsto_const_nhds.mul hw.norm :
        Tendsto (fun n => (R.nnnorm : ℝ)*‖w n‖) atTop (𝓝 ((R.nnnorm : ℝ)*‖(0 : B.range)‖)))
  refine ⟨a,b,ha,?_,hay,?_,?_⟩
  · intro n
    have hrange : B (R (w n)) = J (a n)-J y :=
      congrArg Subtype.val (R.right_inv (w n))
    change B (x+R (w n)) = J (a n)
    rw [map_add,hout,hrange]
    abel
  · simpa only [add_zero] using
      (tendsto_const_nhds.add hRzero : Tendsto b atTop (𝓝 (x+0)))
  · intro n
    have he : b n-x = R (w n) := by dsimp [b]; abel
    rw [he]
    change ‖R (w n)‖ ≤ (R.nnnorm : ℝ)*‖J (a n-y)‖
    rw [map_sub]
    exact R.bound (w n)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualSourceH0_complete : CompleteSpace (OriginalTensorSobolevModule S 1 0) :=
  (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 0).completeSpace_coe
local instance actualAuxiliaryTarget_complete : CompleteSpace (actualAuxiliaryTarget S) :=
  (actualTargetZeroJetReadout S).range.isClosed_topologicalClosure.completeSpace_coe
local instance actualPair_complete (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    CompleteSpace (actualReferencePairSpace S D0) :=
  (actualReferenceHighPairMap S D0).range.isClosed_topologicalClosure.completeSpace_coe

/-- Smooth forcing is approximated inside the original genuine target
core. The SAME low solution is approached by solving only the small
range-valued forcing differences with one fixed norm bound. -/
theorem actualGenuineTarget_lowSolution_sequence
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hclosed : IsClosed ((actualReferencePairOutput S D0).range :
      Set (actualAuxiliaryTarget S)))
    (hfinite : FiniteDimensional ℝ
      (actualAuxiliaryTarget S ⧸ (actualReferencePairOutput S D0).range)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y : actualGraphTarget S) (x : actualReferencePairSpace S D0),
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∃ (a : ℕ → actualGraphTarget S) (b : ℕ → actualReferencePairSpace S D0),
          (∀ n, a n ∈ actualGenuineHighTargetCore S) ∧
          (∀ n, actualReferencePairOutput S D0 (b n) = actualHighToBaseTarget S (a n)) ∧
          Tendsto a atTop (𝓝 y) ∧ Tendsto b atTop (𝓝 x) ∧
          ∀ n, ‖b n-x‖ ≤ C*‖actualHighToBaseTarget S (a n-y)‖ := by
  exact lowSolutionSequence_of_rangeSequence
    (actualReferencePairOutput S D0) hclosed (actualHighToBaseTarget S)
    (actualGenuineHighTargetCore S)
    (actualGenuineTarget_lowRange_sequence S D0 hclosed hfinite)

#print axioms actualGenuineTarget_lowSolution_sequence
end KnotHolonomy.ContractRevision20261030.ActualGenuineTargetLowSolutionSequence
end
