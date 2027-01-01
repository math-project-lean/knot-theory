import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosedRange
import KnotHolonomy.ContractRevision20261030.ActualReferenceAnnihilatorFiniteDimensional

/-!
SOURCE_ONLY until the standalone actual ClosedRange, actual adjoint
finite-kernel consumer and this module have matching complete kernel-on
receipts. The original two public theorem headers are unchanged.

Only the SAME bounded output B on the complete original value/output
pair is considered. The first theorem reuses the standalone primal
finite-kernel/closed-range theorem. The second combines that result and
the actual adjoint finite kernel, without replaying compactness or the
primal estimate. The two positive windows are intersected before delta,
every full approved Regular profile and every original D0 realization.
No new analytic Input, high-order lift or numerical index is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Topology
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairFredholm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferencePairGlobalEstimate ActualReferencePairCompactMiddle
open ActualReferenceAnnihilatorFiniteDimensional ActualRegularUniformPhysicalTailEnergy
open HilbertCompactEstimate

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

local instance actualSourceH0_complete :
    CompleteSpace (OriginalTensorSobolevModule S 1 0) :=
  (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 0).completeSpace_coe

local instance actualAuxiliaryTarget_complete : CompleteSpace (actualAuxiliaryTarget S) :=
  (actualTargetZeroJetReadout S).range.isClosed_topologicalClosure.completeSpace_coe

local instance actualPair_complete (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    CompleteSpace (actualReferencePairSpace S D0) :=
  (actualReferenceHighPairMap S D0).range.isClosed_topologicalClosure.completeSpace_coe

/-- Only the already proved finite-kernel/closed-range result and actual
adjoint kernel are packaged here. The compact estimate is not replayed. -/
private theorem closedRange_finiteAdjoint_fredholm
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hclosed : IsClosed (range T))
    (hker : FiniteDimensional ℝ T.ker)
    (hAdj : FiniteDimensional ℝ (ContinuousLinearMap.adjoint T).ker) :
    T.IsFredholm := by
  have hcoker := HilbertFiniteCokernel.finiteDimensional_cokernel_of_adjoint_kernel T hclosed hAdj
  letI : CompleteSpace T.range := hclosed.completeSpace_coe
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  refine ⟨?_,hclosed,hker,hcoker,T.ker.isTopCompl_orthogonal.closedComplemented⟩
  change IsQuotientMap T.rangeRestrict
  have hsurj : Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
  exact (T.rangeRestrict.isOpenMap hsurj).isQuotientMap T.rangeRestrict.continuous hsurj

include hS in
/-- The primal pair-norm estimate and the actual SAME C4 compact map
give finite kernel and closed range, without an adjoint premise. -/
theorem exists_actualRegularUniformReferencePairFiniteKernelClosedRange :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
          (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
            S.bundle S.atlas (fun _ => True) delta phi)
          (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
          actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            FiniteDimensional ℝ (actualReferencePairOutput S D0).ker ∧
              IsClosed (range (actualReferencePairOutput S D0)) := by
  exact ActualReferencePairClosedRange.exists_actualRegularUniformReferencePairFiniteKernelClosedRange S hS

include hS in
/-- Only the original low pair output is Fredholm. The two geometry
windows are intersected before delta and every profile/realization;
neither compactness nor finite adjoint kernel is a new input. -/
theorem exists_actualRegularUniformReferencePairFredholm :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
          (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
            S.bundle S.atlas (fun _ => True) delta phi)
          (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
          actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            (actualReferencePairOutput S D0).IsFredholm := by
  have hprimalResult :=
    ActualReferencePairClosedRange.exists_actualRegularUniformReferencePairFiniteKernelClosedRange S hS
  trace "PAIR_FREDHOLM_PRIMAL_RESULT"
  rcases hprimalResult with ⟨epsilonP,hepsilonP,hprimal⟩
  have hadjointResult := exists_actualReferencePairOutput_adjoint_kernel_finiteDimensional S hS
  trace "PAIR_FREDHOLM_ADJOINT_RESULT"
  rcases hadjointResult with ⟨epsilonA,hepsilonA,hadjoint⟩
  refine ⟨min epsilonP epsilonA,lt_min hepsilonP hepsilonA,?_⟩
  intro delta hdelta
  have hdeltaP : ∀ side, 0 < delta side ∧ delta side < epsilonP :=
    fun side => ⟨(hdelta side).1,(hdelta side).2.trans_le (min_le_left _ _)⟩
  have hdeltaA : ∀ side, 0 < delta side ∧ delta side < epsilonA :=
    fun side => ⟨(hdelta side).1,(hdelta side).2.trans_le (min_le_right _ _)⟩
  intro phi hphi D0 hD0
  have hP := hprimal delta hdeltaP phi hphi D0 hD0
  have hAdj := hadjoint delta hdeltaA phi hphi D0 hD0
  trace "PAIR_FREDHOLM_ACTUAL_FINITE_AND_CLOSED"
  let NX : NormedSpace ℝ (actualReferencePairSpace S D0) := inferInstance
  let NY : NormedSpace ℝ (actualAuxiliaryTarget S) := inferInstance
  let IX : InnerProductSpace ℝ (actualReferencePairSpace S D0) :=
    { (inferInstance : InnerProductSpace ℝ (actualReferencePairSpace S D0)) with
      toNormedSpace := NX }
  let IY : InnerProductSpace ℝ (actualAuxiliaryTarget S) :=
    { (inferInstance : InnerProductSpace ℝ (actualAuxiliaryTarget S)) with
      toNormedSpace := NY }
  have hgeneric := @closedRange_finiteAdjoint_fredholm
    (actualReferencePairSpace S D0) (actualAuxiliaryTarget S)
    inferInstance IX inferInstance inferInstance IY inferInstance
  trace "PAIR_FREDHOLM_GENERIC_INSTANTIATION"
  exact hgeneric (actualReferencePairOutput S D0) hP.2 hP.1 hAdj

#print axioms exists_actualRegularUniformReferencePairFiniteKernelClosedRange
#print axioms exists_actualRegularUniformReferencePairFredholm
end KnotHolonomy.ContractRevision20261030.ActualReferencePairFredholm
end
