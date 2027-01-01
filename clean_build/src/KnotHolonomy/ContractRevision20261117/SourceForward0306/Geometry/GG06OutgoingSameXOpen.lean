import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingSameXProjection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceCapFullDiskTransition GP02
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (G : Completion.Geometry d.disk)
def outgoingBallIntoClosed (q : capAttachmentBall x d) : ClosedBall4 :=
  ⟨q.val,Metric.ball_subset_closedBall q.property⟩
theorem outgoingBallIntoClosed_continuous : Continuous (outgoingBallIntoClosed x d) :=
  continuous_subtype_val.subtype_mk _
include hn in
theorem outgoingPieceProj_open : IsOpenMap (outgoingPieceProj x d n) := by
  intro U hu
  have ou := (outgoingFullPiece x d n).isOpen.isOpenMap_subtype_val U hu
  have ov := outgoingProjection_open x d n hn _ ou
  have eq : outgoingPieceProj x d n '' U = outgoingBallIntoClosed x d ⁻¹'
      (capBranchedProjection x d n '' (Subtype.val '' U)) := by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨r.val,⟨r,hr,rfl⟩,Subtype.ext rfl⟩
    · rintro ⟨_,⟨r,hr,rfl⟩,eq⟩
      exact ⟨r,hr,Subtype.ext (congrArg (fun q : ClosedBall4 => q.val) eq)⟩
  rw [eq]
  exact ov.preimage (outgoingBallIntoClosed_continuous x d)
include hn in
theorem outgoingSameX_open : IsOpenMap (outgoingSameXProj x d n G) :=
  (outgoingInclusion_open x d G).isOpenMap.comp (outgoingPieceProj_open x d n hn)
#print axioms outgoingSameX_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
