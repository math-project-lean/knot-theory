import GG39bNativeOutgoingScalarTransfer

/-! Literal original cap/retained quotient relations, including the full
branched native boundary and unchanged original raw clock. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalSeam
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001
open Geometry.GG41 Geometry.GG41Original Geometry.GG02.Outgoing809
open GG39bOriginalNative GG39bNativeCapScalar
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem seam_exact (p : actualTwoCapParameters x d) :
    leftInclusion (actualTwoCapOverlap x d S.completion) (actualTwoCapPoint x d p)=
      copy x d n S (actualTwoCapOriginalPoint x d S.completion p) := by
  apply (left_right_eq_iff _ _ _).mpr
  constructor
  · rw [actualTwoCapOverlap,OpenPartialHomeomorph.trans_source]
    simp only [OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source,preimage_univ,inter_univ]
    exact ⟨p,rfl⟩
  · simp only [actualTwoCapOverlap,OpenPartialHomeomorph.trans_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply,IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- The cap scalar and retained scalar are the same quotient function. -/
theorem incoming_copy (p : UnitS3×capAttachmentTimeOpen x d) :
    incomingCollarProjection x d n S p=
      copy x d n S (incomingAttachmentOriginalPoint x d S.completion (incomingNativeSphereMap n p.1,p.2)) := by
  have hp : incomingNativeBallMap n (incomingAttachmentCapPoint x d p)=
      incomingAttachmentCapPoint x d (incomingNativeSphereMap n p.1,p.2) := by
    apply Subtype.ext
    exact incomingProductCap_projection x d n p
  change Geometry.GP942.Rescue809.incomingInclusion x d S.completion
    (incomingNativeBallMap n (incomingAttachmentCapPoint x d p))=_
  rw [hp]
  exact seam_exact x d n S (.inr (incomingNativeSphereMap n p.1,p.2))

def outgoingFullPiece (p : OutgoingProductCollar x d n) : actual962FullPiece x d n :=
  ⟨(outgoingFullProductMap x d n p).val.2,by
    change (capBranchedProjection x d n (outgoingFullProductMap x d n p).val.2).val∈capAttachmentBall x d
    rw [(outgoingFullProductMap x d n p).property]
    exact (capAttachmentCapPoint x d (outgoingFullProductMap x d n p).val.1).property⟩

#print axioms seam_exact
#print axioms incoming_copy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalSeam
