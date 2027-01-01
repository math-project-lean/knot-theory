import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingFilledSeam
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingNativeSeam

import HistoricalRetainedNativeFullSlotsV2

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAttachmentParameterSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
theorem actualOutgoingFilledRegularCap (z : ActualOutgoingFilledSeam x d n) (hz : z.val.2 ∉ range (capBranchInclusion x d n)) :
    (capAttachmentCapPoint x d z.val.1).val ∉ sourceCapDivisor x d := by
  have h := capBranchedProjection_divisor_iff x d n z.val.2
  rw [z.property] at h
  exact fun e => hz (h.mp e)
include G in
theorem actualIncomingFilledRegularCap (z : IncomingNativeFilledSeam x d n) (hz : z.val.2 ≠ 0) :
    incomingAttachmentCapPoint x d z.val.1 ∉ incomingCapDivisor := by
  intro h
  apply hz
  apply (incomingNativeSeam_original_axis x d G n z).mpr
  exact (actualIncomingAttachment_divisor_iff x d G z.val.1).mp h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
