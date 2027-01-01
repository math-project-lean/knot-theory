import P053E29OriginalOutgoingPhysicalFibres
import GG39bActualCoarseBoundary
/-! Openness of the original outgoing physical projection follows from
its preserved cap and boundary projections and the original open gluing. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical Geometry.GG02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

include hn in
theorem interior_projection_open : IsOpenMap (outgoingNativeInteriorToPhysical x d n) := by
  let j : capAttachmentBall x d → ClosedBall4 := fun p =>
    ⟨p.val,by
      have h : ‖p.val‖ < 1 := mem_ball_zero_iff.mp p.property
      simpa only [Metric.mem_closedBall,dist_zero_right] using h.le⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  intro V hV
  have ho := originalOutgoingProjection_openMap x d n hn _
    ((nativeAuxCapInterior x d n).isOpen.isOpenMap_subtype_val _ hV)
  have he : outgoingNativeInteriorToPhysical x d n '' V =
      j ⁻¹' (capBranchedProjection x d n '' (Subtype.val '' V)) := by
    ext p
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.val,⟨a,ha,rfl⟩,Subtype.ext rfl⟩
    · rintro ⟨a,⟨b,hb,rfl⟩,he⟩
      exact ⟨b,hb,Subtype.ext (congrArg (fun z : ClosedBall4 => z.val) he)⟩
  rw [he]
  exact ho.preimage hj

include hn in
theorem tail_projection_open : IsOpenMap (outgoingNativeTailToPhysical x d n) :=
  (GG39bCoarseBoundary.outgoingOpen n hn x d).prodMap IsOpenMap.id

theorem physical_projection_open : IsOpenMap (outgoingNativeToPhysical x d n hn) := by
  let L := leftInclusion (outgoingActualNativeOverlap x d n hn)
  let R := rightInclusion (outgoingActualNativeOverlap x d n hn)
  let LP := leftInclusion (outgoingAuxiliaryOverlap x d)
  let RP := rightInclusion (outgoingAuxiliaryOverlap x d)
  let P := outgoingNativeToPhysical x d n hn
  intro V hV
  have he : P '' V =
      LP '' (outgoingNativeInteriorToPhysical x d n '' (L ⁻¹' V)) ∪
      RP '' (outgoingNativeTailToPhysical x d n '' (R ⁻¹' V)) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨r,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) q
      cases r with
      | inl a => exact Or.inl ⟨_,⟨a,hq,rfl⟩,(outgoingNativeToPhysical_on_left x d n hn a).symm⟩
      | inr t => exact Or.inr ⟨_,⟨t,hq,rfl⟩,(outgoingNativeToPhysical_on_tail x d n hn t).symm⟩
    · rintro (⟨_,⟨a,ha,rfl⟩,rfl⟩|⟨_,⟨t,ht,rfl⟩,rfl⟩)
      · exact ⟨L a,ha,outgoingNativeToPhysical_on_left x d n hn a⟩
      · exact ⟨R t,ht,outgoingNativeToPhysical_on_tail x d n hn t⟩
  rw [he]
  exact ((leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).isOpenMap _
    (interior_projection_open x d n hn _
      (hV.preimage (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous))).union
    ((rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).isOpenMap _
      (tail_projection_open x d n hn _
        (hV.preimage (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous)))

#print axioms interior_projection_open
#print axioms tail_projection_open
#print axioms physical_projection_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
