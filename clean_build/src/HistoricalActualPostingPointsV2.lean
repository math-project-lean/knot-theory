import HistoricalUnconditionalSignedRetainedSlots
set_option maxHeartbeats 2500000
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
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold

def outgoing755_retainedPoint (β : ℝ) (z : ActualOutgoingFilledSeam x d n)
    (hz : z.val.2 ∉ range (capBranchInclusion x d n)) (below : z.val.1.2.val < β) :
    retainedOriginalComplementOpen x d G β := by
  have hoff : capAttachmentOriginalPoint x d G z.val.1 ∈ originalComplementOpen x d G := by
    intro h
    apply actualOutgoingFilledRegularCap x d n z hz
    apply (actualTwoCapDivisor_outgoing_readback x d G (capAttachmentCapPoint x d z.val.1)).mp
    rw [actualTwoCapAttachment_outgoing_identification]
    exact (actualTwoCapDivisor_right x d G _).mpr h
  exact ⟨⟨capAttachmentOriginalPoint x d G z.val.1,hoff⟩,
    (outgoing_parameter_mem_retained_iff x d G β z.val.1).mpr below⟩

theorem outgoing755_literal_cap_retained_post (β : ℝ) (z : ActualOutgoingFilledSeam x d n)
    (hz : z.val.2 ∉ range (capBranchInclusion x d n)) (below : z.val.1.2.val < β) :
    outgoingComplementInclusion x d G ⟨capAttachmentCapPoint x d z.val.1,actualOutgoingFilledRegularCap x d n z hz⟩ =
    retainedOriginalComplementInclusion x d G β (outgoing755_retainedPoint x d G n β z hz below) := by
  exact Subtype.ext (actualTwoCapAttachment_outgoing_identification x d G z.val.1)

def incoming755_retainedPoint (β : ℝ) (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) (below : z.val.1.2.val < β) :
    retainedOriginalComplementOpen x d G β := by
  have hoff : incomingAttachmentOriginalPoint x d G z.val.1 ∈ originalComplementOpen x d G := by
    intro h
    apply actualIncomingFilledRegularCap x d G n z hz
    apply (actualTwoCapDivisor_incoming_readback x d G (incomingAttachmentCapPoint x d z.val.1)).mp
    rw [actualTwoCapAttachment_incoming_identification]
    exact (actualTwoCapDivisor_right x d G _).mpr h
  exact ⟨⟨incomingAttachmentOriginalPoint x d G z.val.1,hoff⟩,
    (incoming_parameter_mem_retained_iff x d G β z.val.1).mpr below⟩

theorem incoming755_literal_cap_retained_post (β : ℝ) (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) (below : z.val.1.2.val < β) :
    incomingComplementInclusion x d G ⟨incomingAttachmentCapPoint x d z.val.1,actualIncomingFilledRegularCap x d G n z hz⟩ =
    retainedOriginalComplementInclusion x d G β (incoming755_retainedPoint x d G n β z hz below) := by
  exact Subtype.ext (actualTwoCapAttachment_incoming_identification x d G z.val.1)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
