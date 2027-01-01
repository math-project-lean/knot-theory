import Outgoing760DownstairsSmooth
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod

open SourceCapPuncturedProjection SourceActualCapEvenlyCovered SourceActualCapCyclicCover
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement


theorem outgoing760_ordinary_fibre (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (y : outgoingComplementOpen x d) :
    ∃ q : CapCyclicComplementCover x d n,
      capBranchedProjection x d n (capCoverInclusion x d n q)=actualOutgoingClosedBallPoint x d y := by
  obtain ⟨a,ha⟩ := SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n
    (actualOutgoingClosedBallPoint x d y)
  have off : a∈range (capCoverInclusion x d n) := by
    rw [capCoverInclusion_range_eq_projection_complement]
    change (capBranchedProjection x d n a).val∉SourceActualSeifertCap.sourceCapDivisor x d
    rw [ha]
    exact y.property
  obtain ⟨q,rfl⟩ := off
  exact ⟨q,ha⟩
#print axioms outgoing760_ordinary_fibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
