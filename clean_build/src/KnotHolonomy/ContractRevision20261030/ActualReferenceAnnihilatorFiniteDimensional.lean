import KnotHolonomy.ContractRevision20261030.ActualReferencePairAdjointKernel
import KnotHolonomy.ContractRevision20261030.ActualReferenceAnnihilatorCompactMiddle
import KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorGlobalL2
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The one needed finite-dimensionality consumer for the SAME original
closed-pair output adjoint.  Its kernel consists exactly of annihilators
of the original m-core outputs.  The existing ordinary/full-normal
compact-middle callers restrict the two genuine target zero jets to C4.
The same-target global L2 estimate controls the kernel norm by these
two observations.  Their product is compact, so the identity on the
closed kernel is compact and that kernel is finite dimensional.

The local compact-middle import still has its unverified 41-module PDE
dependency chain.  The new global L2 supplier is also SOURCE_ONLY.
This file does not promote either dependency or itself to a proved result.

Epsilon precedes delta, every admitted Regular profile, D0 and its
annihilator.  The auxiliary chart anchor and the ambient compact C4
are supplied internally from the original geometry.  The product of
the observations is only a compact observation space; it does not
replace the original scalar/self-dual target norm.
No range-closedness, Fredholmness, high-order lift or numerical index
conclusion is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceAnnihilatorFiniteDimensional
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeOriginalComplementAnchor PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualReferencePairClosure ActualReferencePairAdjointKernel
open ActualReferenceCorePhysicalPairing ActualReferenceAnnihilatorCompactMiddle
open ActualH0CompactPhysicalRestriction ActualRegularUniformPhysicalTailEnergy
open ActualEndAnnihilatorGlobalL2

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

include hS in
/-- Finite dimensionality of the actual pair-output adjoint kernel, using
only the original core annihilator, its same C4 compact readouts and the
same-target global estimate.  There is no new analytic input hypothesis. -/
theorem exists_actualReferencePairOutput_adjoint_kernel_finiteDimensional :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
          (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
            S.bundle S.atlas (fun _ => True) delta phi)
          (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
          actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            FiniteDimensional ℝ (LinearMap.ker
              (ContinuousLinearMap.adjoint (𝕜 := ℝ)
                (E := actualReferencePairSpace S D0) (F := actualAuxiliaryTarget S)
                (actualReferencePairOutput S D0)).toLinearMap) := by
  classical
  trace "ANNIHILATOR_FD_0_BEGIN"
  have hestimates := exists_actualEndAnnihilatorGlobalL2 S hS (1 : Circle)
  trace "ANNIHILATOR_FD_1_GLOBAL_ESTIMATE"
  let epsilon : ℝ := Classical.choose hestimates
  have hepsilon : 0 < epsilon := (Classical.choose_spec hestimates).1
  have hglobal := (Classical.choose_spec hestimates).2
  trace "ANNIHILATOR_FD_1A_GLOBAL_WITNESS_PROJECTIONS"
  refine ⟨epsilon,hepsilon,?_⟩
  trace "ANNIHILATOR_FD_1B_EPSILON_SUPPLIED"
  intro delta hdelta
  trace "ANNIHILATOR_FD_1C_DELTA_ARGUMENTS"
  have hdeltaEstimate := hglobal delta hdelta
  trace "ANNIHILATOR_FD_1D_DELTA_ESTIMATE"
  let Cdelta : ℝ := Classical.choose hdeltaEstimate
  have hCdelta : 0 < Cdelta := (Classical.choose_spec hdeltaEstimate).1
  have hprofiles := (Classical.choose_spec hdeltaEstimate).2
  trace "ANNIHILATOR_FD_1E_DELTA_WITNESS_PROJECTIONS"
  intro phi hphi D0 hD0
  trace "ANNIHILATOR_FD_2_PROFILE_ARGUMENTS"
  let T := ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := actualReferencePairSpace S D0) (F := actualAuxiliaryTarget S)
    (actualReferencePairOutput S D0)
  let N : Submodule ℝ (actualAuxiliaryTarget S) := LinearMap.ker T.toLinearMap
  letI : CompleteSpace N := T.isClosed_ker.completeSpace_coe
  let V : N →L[ℝ] actualAuxiliaryTarget S := N.subtypeL
  trace "ANNIHILATOR_FD_3_KERNEL_CARRIER"
  have hV : ∀ y : N,
      actualReferenceCoreOutputAnnihilator (withWeight S delta phi) D0 (V y) := by
    intro y
    exact (actualReferencePairOutput_adjoint_kernel_iff S D0 y.val).mp y.property
  trace "ANNIHILATOR_FD_4_CORE_ANNIHILATOR"
  have hobs := actualReferenceAnnihilator_ambientCompact_readouts
    (withWeight S delta phi) (actualGeometryConditions_withWeight S hS delta phi)
    hphi (nativeOriginalComplementAnchor S.completion) D0 hD0 V hV
    {q : Completion.Ambient d | actualAttachedTime d q ≤ (4 : ℝ)}
    (nativeAttachedTime_sublevel_isCompact d (4 : ℝ))
  trace "ANNIHILATOR_FD_5_WEIGHTED_COMPACT_OBSERVATIONS"
  let J0 := actualH0PhysicalReadout S 0
    ((actualLowerTargetScalarH0Map S).comp V) (actualBracketInterior S 4)
  let J2 := actualH0PhysicalReadout S 2
    ((actualLowerTargetTwoH0Map S).comp V) (actualBracketInterior S 4)
  have hJ0 : IsCompactOperator J0 := hobs.1
  have hJ2 : IsCompactOperator J2 := hobs.2
  trace "ANNIHILATOR_FD_6_SAME_OBSERVATION_MAPS"
  let J := J0.prod J2
  have hJ : IsCompactOperator J := by
    obtain ⟨C0,hC0,h0⟩ := hJ0
    obtain ⟨C2,hC2,h2⟩ := hJ2
    refine ⟨C0 ×ˢ C2,hC0.prod hC2,?_⟩
    filter_upwards [h0,h2] with y hy0 hy2
    exact ⟨hy0,hy2⟩
  have hbound (y : N) :
      ‖(ContinuousLinearMap.id ℝ N) y‖ ≤ (2*Cdelta)*‖J y‖ := by
    have hsum : ‖J0 y‖+‖J2 y‖ ≤ 2*‖J y‖ := by
      have h0 := norm_fst_le (J y)
      have h2 := norm_snd_le (J y)
      change ‖J0 y‖ ≤ ‖J y‖ at h0
      change ‖J2 y‖ ≤ ‖J y‖ at h2
      linarith only [h0,h2]
    calc
      _ = ‖V y‖ := rfl
      _ ≤ Cdelta*actualAuxiliaryTargetC4SumNorm S (V y) :=
        hprofiles phi hphi D0 hD0 (V y) (hV y)
      _ = Cdelta*(‖J0 y‖+‖J2 y‖) := rfl
      _ ≤ Cdelta*(2*‖J y‖) := mul_le_mul_of_nonneg_left hsum hCdelta.le
      _ = _ := by ring
  have hid : IsCompactOperator (ContinuousLinearMap.id ℝ N) :=
    isCompactOperator_of_norm_le_compact J (ContinuousLinearMap.id ℝ N) hJ
      (2*Cdelta) (mul_nonneg (by norm_num) hCdelta.le) hbound
  trace "ANNIHILATOR_FD_7_COMPACT_IDENTITY"
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ)
    (show IsCompactOperator (id : N → N) from hid)

#print axioms exists_actualReferencePairOutput_adjoint_kernel_finiteDimensional
end KnotHolonomy.ContractRevision20261030.ActualReferenceAnnihilatorFiniteDimensional
end
