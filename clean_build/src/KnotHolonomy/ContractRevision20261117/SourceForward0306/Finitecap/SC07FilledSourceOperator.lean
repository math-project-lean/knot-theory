import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualEndpointCompositions
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualModelRange
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualSpaceTime
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothHomotopyOperator
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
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
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)


local notation "VF" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sourceGr : ∀ k, AddCommGroup (VF k) := fun k => (OmegaF x d n hn k).addCommGroup
local instance sourceMod : ∀ k, Module ℂ (VF k) := fun k => (OmegaF x d n hn k).module
variable (G : ActualPushGeometryV2 x d n hn)

def filledSourceOperator :
    EndpointCochainHomotopy (V := VF) (W := VF) (dFilled x d n hn) (dFilled x d n hn)
      (fun k => (extensionB x d n hn G k).comp (restrictionA x d n hn k)) (fun _ => LinearMap.id) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let H := smoothHomotopyOperator IF actualHalfspace_range_convex actualHalfspace_range_closed
    (filledSpaceTime_smooth x d n hn G)
    (show ContMDiff IF IF ∞ (id : Fc → Fc) from contMDiff_id)
    ((capInterior_inclusion_smooth x d n hn).comp (endpointR_smooth x d n hn G))
    (filledSpaceTime_start x d n hn G) (filledSpaceTime_end x d n hn G)
  refine ⟨H.lower, ?_, ?_⟩
  · rw [extensionRestriction_native x d n hn G 0, ← nativePullback_id (M := Fc) IF 0]
    exact H.degreeZero
  · intro k
    rw [extensionRestriction_native x d n hn G (k+1), ← nativePullback_id (M := Fc) IF (k+1)]
    exact H.degreeSucc k

#print axioms filledSourceOperator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
