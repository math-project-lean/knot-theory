import OriginalOutgoingOrdinaryCover
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapEvenlyCovered SourceActualSeifertCap

theorem originalOutgoingPuncture_range_readback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    range (capCoverInclusion x d n) = (range (capBranchInclusion x d n))ᶜ := by
  rw [capCoverInclusion_range_eq_projection_complement]
  ext z
  change (capBranchedProjection x d n z).val∉sourceCapDivisor x d ↔ z∉range (capBranchInclusion x d n)
  exact not_congr (capBranchedProjection_divisor_iff x d n z)

theorem originalOutgoingPuncturedOpen_readback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    (originalOutgoingPuncturedOpen x d n : Set (CapFilledCarrier x d n)) =
      capBranchedProjection x d n ⁻¹' (capPuncturedBallOpen x d) :=
  capCoverInclusion_range_eq_projection_complement x d n
#print axioms originalOutgoingPuncture_range_readback
#print axioms originalOutgoingPuncturedOpen_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
