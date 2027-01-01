import OriginalOutgoingRegularProjectionOpen
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapEvenlyCovered SourceActualBallSmoothInclusion SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261110
open SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement SourceActualCapAttachment

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledDeckSmooth SourceCapProjectionMatchingNeighborhood
theorem originalOrdinaryLiftAtFullProjection (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ)
    (a:CapFilledCarrier x d n) (q:outgoingComplementOpen x d)
    (ha:capBranchedProjection x d n a=actualOutgoingClosedBallPoint x d q):
    ∃ r:originalOutgoingOrdinaryUpstairsOpen x d n,r.val=a ∧ originalOutgoingOrdinaryProjection x d n r=q := by
  have punct:a∈range (capCoverInclusion x d n):=by
    rw [capCoverInclusion_range_eq_projection_complement]
    change (capBranchedProjection x d n a).val∉sourceCapDivisor x d
    rw [ha]
    exact q.property
  have nm:‖(capBranchedProjection x d n a).val‖<1:=by
    rw [ha]
    have h:q.val.val∈Metric.ball (0:E4) 1:=q.val.property
    change ‖q.val.val‖<1
    simpa only [Metric.mem_ball,dist_zero_right] using h
  refine ⟨⟨a,punct,nm⟩,rfl,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : ClosedBall4=>z.val) ha
#print axioms originalOrdinaryLiftAtFullProjection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
