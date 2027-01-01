import P037OutgoingOriginalCapCoordinates

/-! The two constructed auxiliary-cap weights descend through their actual
finite branched projections. Their positive coarse values read back to the
unchanged full native balls, including every ramification-axis point. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open Geometry.GG02.Outgoing809
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def outgoingCoarseProjection (q : actual962FullPiece x d n) : capAttachmentBall x d :=
  ⟨(capBranchedProjection x d n q.val).val,q.property⟩

theorem outgoingCoarseProjection_surjective : Surjective (outgoingCoarseProjection x d n) := by
  intro p
  let b : ClosedBall4 := ⟨p.val,by
    have hp : p.val ∈ Metric.ball (0 : E4) 1 := p.property
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (show ‖p.val‖ < 1 from by simpa only [Metric.mem_ball,dist_zero_right] using hp).le⟩
  obtain ⟨q,hq⟩ := capBranchedProjection_surjective x d n b
  refine ⟨⟨q,?_⟩,?_⟩
  · change (capBranchedProjection x d n q).val ∈ capAttachmentBall x d
    rw [hq]
    exact p.property
  · apply Subtype.ext
    exact congrArg (fun z : ClosedBall4 => z.val) hq


#print axioms outgoingCoarseProjection
#print axioms outgoingCoarseProjection_surjective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
