import KnotHolonomy.ContractRevision20261030.ActualReferencePairWeightIsometry
import KnotHolonomy.ContractRevision20261030.ActualReferencePairCompactMiddle
import KnotHolonomy.ContractRevision20261030.HilbertCompactEstimate

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until the actual primal compactness dependencies and this
module have matching full kernel-on receipts.

The exact first theorem of the frozen PairFredholm draft is separated
only to remove the second theorem's adjoint import dependency. Its
statement and original quantifier order are unchanged. Proof-only
application staging and literal same-map transport are recorded in the
validation receipts. No
compactness, PDE regularity or closability is made a new final input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairClosedRange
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
open ActualRegularUniformPhysicalTailEnergy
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

private abbrev actualPairMiddleTarget :=
  Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
    (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    1 0) 2 (S.measure.restrict (actualBracketInterior S 4))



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
  have hestimates := exists_actualRegularUniformReferencePairEstimate S hS (1 : Circle)
  trace "PAIR_CLOSED_RANGE_1_UNIFORM_ESTIMATE"
  rcases hestimates with ⟨epsilon,hepsilon,hestimate⟩
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨C,hC,hprofiles⟩ := hestimate delta hdelta
  intro phi hphi D0 hD0
  trace "PAIR_CLOSED_RANGE_2_PROFILE_ARGUMENTS"
  have hJweighted := actualReferencePairMiddleReadout_isCompact (withWeight S delta phi)
    (actualGeometryConditions_withWeight S hS delta phi)
    (reducible := fun _ => True) (delta := delta) hphi D0 hD0
  trace "PAIR_CLOSED_RANGE_3_WEIGHTED_COMPACT_MAP"
  have hJ : IsCompactOperator (actualReferencePairMiddleReadout S D0) :=
    ActualReferencePairWeightIsometry.actualPairMiddleReadout_compact_withWeight
      S delta phi D0 hJweighted
  trace "PAIR_CLOSED_RANGE_4_SAME_COMPACT_MAP"
  let NX : NormedSpace ℝ (actualReferencePairSpace S D0) := inferInstance
  let NY : NormedSpace ℝ (actualAuxiliaryTarget S) := inferInstance
  let IX : InnerProductSpace ℝ (actualReferencePairSpace S D0) :=
    { (inferInstance : InnerProductSpace ℝ (actualReferencePairSpace S D0)) with
      toNormedSpace := NX }
  let IY : InnerProductSpace ℝ (actualAuxiliaryTarget S) :=
    { (inferInstance : InnerProductSpace ℝ (actualAuxiliaryTarget S)) with
      toNormedSpace := NY }
  have hgeneric := @finite_kernel_closed_range_of_compact_estimate
    (actualReferencePairSpace S D0) (actualAuxiliaryTarget S) (actualPairMiddleTarget S)
    inferInstance IX inferInstance inferInstance IY inferInstance inferInstance
  trace "PAIR_CLOSED_RANGE_5_GENERIC_INSTANTIATION"
  have hmaps := hgeneric (actualReferencePairOutput S D0) (actualReferencePairMiddleReadout S D0)
  trace "PAIR_CLOSED_RANGE_6_ACTUAL_MAPS"
  have hcompact := hmaps hJ
  have hconstant := hcompact C hC
  trace "PAIR_CLOSED_RANGE_7_CONSTANT_BEFORE_PROFILE"
  exact hconstant (hprofiles phi hphi D0 hD0)

#print axioms exists_actualRegularUniformReferencePairFiniteKernelClosedRange
end KnotHolonomy.ContractRevision20261030.ActualReferencePairClosedRange
end
