import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualCochainMapsV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PullbackComposition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option quotPrecheck false
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)

variable (G : ActualPushGeometryV2 x d n hn)

theorem extensionRestriction_native (k : ℕ) :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    letI := capInteriorEuclideanIsManifold x d n hn
    (extensionB x d n hn G k).comp (restrictionA x d n hn k) =
      nativeSmoothPullback IF IF ((capInterior_inclusion_smooth x d n hn).comp
        (endpointR_smooth x d n hn G)) k := by
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have h := nativePullback_comp IF IM IF (capInterior_inclusion_smooth x d n hn)
    (endpointR_smooth x d n hn G) k
  ext a : 1
  apply Subtype.ext
  exact congrArg (fun b : OmegaF x d n hn k => b.val) (LinearMap.congr_fun h a)

theorem restrictionExtension_native (k : ℕ) :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    letI := capInteriorEuclideanIsManifold x d n hn
    (restrictionA x d n hn k).comp (extensionB x d n hn G k) =
      (toRetainedOrdinary x d n hn k).comp
        ((nativeSmoothPullback IM IM ((endpointR_smooth x d n hn G).comp
          (capInterior_inclusion_smooth x d n hn)) k).comp (fromRetainedOrdinary x d n hn k)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have h := nativePullback_comp IM IF IM (endpointR_smooth x d n hn G)
    (capInterior_inclusion_smooth x d n hn) k
  ext a : 1
  apply Subtype.ext
  exact congrArg (fun b : ordinaryNativeSubmodule x d n hn k => b.val)
    (LinearMap.congr_fun h (fromRetainedOrdinary x d n hn k a))

#print axioms extensionRestriction_native
#print axioms restrictionExtension_native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
