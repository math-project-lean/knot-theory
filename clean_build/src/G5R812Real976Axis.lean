import G5R812Actual950AxisCoordinatesV2
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledCompact
theorem actual976_outgoing_axis_equal (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (z w : CapFilledCarrier x d n) (hz : z ∈ range (capBranchInclusion x d n))
    (h : capBranchedProjection x d n z=capBranchedProjection x d n w) : w=z := by
  rcases hz with ⟨p, rfl⟩
  exact original770_branch_fibre_singleton x d n p w h.symm
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
theorem actual976_incoming_axis_equal (n : ℕ) (z w : incomingCapBall)
    (hz : incomingNormalCoordinate z.val=0)
    (h : incomingNativeBallMap n z=incomingNativeBallMap n w) : w=z := by
  have eq : incomingNativeCover n z.val=incomingNativeCover n w.val := congrArg Subtype.val h
  have hw : incomingNormalCoordinate w.val=0 :=
    (incomingNativeCover_axis_iff n w.val).mp
      (eq ▸ (incomingNativeCover_axis_iff n z.val).mpr hz)
  apply Subtype.ext
  exact (incomingNativeCover_fixes_axis n w.val hw).symm.trans
    (eq.symm.trans (incomingNativeCover_fixes_axis n z.val hz))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
