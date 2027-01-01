import P015OutgoingFullProduct

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- The literal full cap collar is open in the same native filled cap carrier. -/
def outgoingFilledCapCollarOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨{c | ∃ b : OutgoingParameter x d,
    (capBranchedProjection x d n c).val = (capAttachmentCapPoint x d b).val},by
    have hc : Topology.IsOpenEmbedding (fun b : OutgoingParameter x d => (capAttachmentCapPoint x d b).val) :=
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).comp (capAttachmentCapPoint_isOpenEmbedding x d)
    have h := hc.isOpen_range.preimage
      (continuous_subtype_val.comp (capBranchedProjection_continuous x d n))
    convert h using 1
    ext c
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,hb.symm⟩
    · rintro ⟨b,hb⟩
      exact ⟨b,hb.symm⟩⟩

@[simp] theorem outgoingFilledCapCollarOpen_coe :
    (outgoingFilledCapCollarOpen x d n : Set (CapFilledCarrier x d n)) =
      {c | ∃ b : OutgoingParameter x d,
        (capBranchedProjection x d n c).val = (capAttachmentCapPoint x d b).val} := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
