import P053N12OriginalChannelSource
import I13OriginalNormalizedConjugation

/-! Actual differential cores on the original I13 native channel.
The operator is constructed from its same connection, Levi-Civita slots,
metric trace and genuine self-dual exterior projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039OriginalChannelOperator
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages I13OriginalGlobalPairing I13OriginalGlobalTransport
open P036OriginalTargetDensity

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

/-- Actual positive-trace and projected exterior reference differential. -/
def ordinaryCore : D.SourceCore →ₗ[ℝ] D.TargetCore :=
  I13OriginalNormalizedConjugation.ordinaryCore D.atlasLaws BL D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant
    (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws

/-- Same actual derivative with the fixed minus-trace/sqrt-two normalization. -/
def normalizedCore : D.SourceCore →ₗ[ℝ] D.TargetCore :=
  I13OriginalNormalizedConjugation.normalizedCore D.atlasLaws BL D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant
    (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws

/-- The sole weight here is the supplied channel weight, never the retained
original complement's independent phi. -/
def weightedOrdinaryCore : D.SourceCore →ₗ[ℝ] D.TargetCore :=
  I13OriginalNormalizedConjugation.conjugatedOrdinaryCore D.atlasLaws BL D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant
    (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws D.weight

def weightedNormalizedCore : D.SourceCore →ₗ[ℝ] D.TargetCore :=
  I13OriginalNormalizedConjugation.conjugatedNormalizedCore D.atlasLaws BL D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant
    (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws D.weight

theorem ordinary_weight_removal (s : D.SourceCore) :
    weightedOrdinaryCore D BL s =
      (targetEquiv (D.ordered 0) D.alternating2 D.hodge D.weight).symm
        (ordinaryCore D BL (coreEquiv (D.ordered 1).toNativeLinearTransport D.weight s)) :=
  I13OriginalNormalizedConjugation.conjugatedOrdinaryCore_global D.atlasLaws BL D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant
    (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws D.weight s

theorem normalized_weight_removal (s : D.SourceCore) :
    weightedNormalizedCore D BL s =
      (targetEquiv (D.ordered 0) D.alternating2 D.hodge D.weight).symm
        (normalizedCore D BL (coreEquiv (D.ordered 1).toNativeLinearTransport D.weight s)) :=
  I13OriginalNormalizedConjugation.conjugatedNormalizedCore_global D.atlasLaws BL D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant
    (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws D.weight s

/-- Literal same-channel full-native core graph of the normalized weighted
first differential in the original finite-order source/target carriers. -/
def weightedCoreGraph (m : ℕ) : Set (D.SourceSpace m × D.TargetSpace (m-1)) :=
  range (fun s : D.SourceCore =>
    (D.sourceInsertion m s, D.targetInsertion (m-1) (weightedNormalizedCore D BL s)))

def closedWeightedGraph (m : ℕ) : Set (D.SourceSpace m × D.TargetSpace (m-1)) :=
  closure (weightedCoreGraph D BL m)

theorem core_mem_closedWeightedGraph (m : ℕ) (s : D.SourceCore) :
    (D.sourceInsertion m s, D.targetInsertion (m-1) (weightedNormalizedCore D BL s)) ∈
      closedWeightedGraph D BL m := subset_closure (mem_range_self s)

#print axioms ordinaryCore
#print axioms weightedNormalizedCore
#print axioms ordinary_weight_removal
#print axioms normalized_weight_removal
#print axioms closedWeightedGraph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039OriginalChannelOperator
