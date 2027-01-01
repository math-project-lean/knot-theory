import OriginalOutgoingProjectionLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapEvenlyCovered
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

include hn in
theorem original_outgoing_covering : IsCoveringMapOn (capBranchedProjection x d n)
    (capPuncturedBallOpen x d : Set ClosedBall4) := by
  intro y hy
  exact (capBranchedProjection_evenlyCovered_degree x d n hn ⟨y,hy⟩).1.to_isEvenlyCovered_preimage

include hn in
theorem original_outgoing_global_continuous_lift (c : C(ℝ,ClosedBall4))
    (stay : ∀ t,c t ∈ capPuncturedBallOpen x d)
    (a : CapFilledCarrier x d n) (ha : capBranchedProjection x d n a=c 0) :
    ∃ L : C(ℝ,CapFilledCarrier x d n), L 0=a ∧
      ∀ t,capBranchedProjection x d n (L t)=c t := by
  obtain ⟨L,⟨start,proj⟩,_⟩ := (original_outgoing_covering x d n hn).existsUnique_continuousMap_lifts c ha stay
  exact ⟨L,start,fun t=>congrFun proj t⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
