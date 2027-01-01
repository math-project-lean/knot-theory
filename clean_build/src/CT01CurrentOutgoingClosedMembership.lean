import CT01CurrentOutgoingPhysicalProductCollar
import CT01CurrentSurfaceCompactCoverPullback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingClosedMembership
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralSourceCircleHomeomorph
open SourceTruncatedCollarGluing SourceActualIncomingAttachment001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPointCoreClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSurfaceCompactCoverPullback
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalProductCollar
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "e" => actualTwoCapOverlap x d G

private theorem ct01_outgoing_product_cap_rep (q : Circle × T) :
    (ct01CurrentOutgoingPhysicalProduct x d G q).val =
      leftInclusion e (Sum.inl (capAttachmentCapPoint x d (d.representative q.1,q.2))) := by
  change leftInclusion e (Sum.inl
      (pushedOutgoing x d (physicalOutgoingOverlapParam x d G q).val).val) = _
  rw [physicalOutgoingOverlapParam_point]

/-- On the exact open outgoing product collar the two current compact
subsets are complementary closed half-products, cut at the supplied t. -/
theorem ct01_current_outgoing_product_closed_membership (t : T) (q : Circle × T) :
    (ct01CurrentOutgoingPhysicalProduct x d G q ∈ ct01SourceCapsCompact x d G t ↔
      t.val ≤ q.2.val) ∧
    (ct01CurrentOutgoingPhysicalProduct x d G q ∈ ct01SourceRetainedCompact x d G t ↔
      q.2.val ≤ t.val) := by
  let p : UnitS3 × T := (d.representative q.1,q.2)
  have hcap : (ct01CurrentOutgoingPhysicalProduct x d G q).val =
      leftInclusion e (Sum.inl (capAttachmentCapPoint x d p)) :=
    ct01_outgoing_product_cap_rep x d G q
  have hret : (ct01CurrentOutgoingPhysicalProduct x d G q).val =
      rightInclusion e (capAttachmentOriginalPoint x d G p) :=
    hcap.trans (actualTwoCapAttachment_outgoing_identification x d G p)
  have Hc := ct01_actual_outgoing_point_core_iff x d t.val p
  have Hr : (capAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+t.val) ↔
      q.2.val ≤ t.val := by
    change actualAttachedTime d.disk (Geometry.GP01.actualOriginalSidePoint x d G true p).val ≤
      2+t.val ↔ q.2.val ≤ t.val
    rw [originalBand_clock]
    change 2+q.2.val ≤ 2+t.val ↔ _
    constructor <;> intro h <;> linarith
  constructor
  · change (ct01CurrentOutgoingPhysicalProduct x d G q).val ∈
        range (ct01CompactBothCapsInsertion x d G t) ↔ _
    rw [hcap]
    constructor
    · rintro ⟨a, ha⟩
      have eq := (leftInclusion_isOpenEmbedding e).injective ha
      cases a with
      | inl a =>
        change Sum.inl (⟨a.val, _⟩ : capAttachmentBall x d) =
          Sum.inl (capAttachmentCapPoint x d p) at eq
        have hv := congrArg Subtype.val (Sum.inl.inj eq)
        exact Hc.mp (hv ▸ a.property)
      | inr a =>
        change Sum.inr (⟨a.val, _⟩ : _root_.KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001.incomingCapBall) =
          Sum.inl (capAttachmentCapPoint x d p) at eq
        cases eq
    · intro h
      exact ⟨Sum.inl ⟨(capAttachmentCapPoint x d p).val, Hc.mpr h⟩, rfl⟩
  · change (ct01CurrentOutgoingPhysicalProduct x d G q).val ∈
        range (ct01CompactRetainedInsertion x d G t) ↔ _
    rw [hret]
    constructor
    · rintro ⟨a, ha⟩
      have eq := (rightInclusion_isOpenEmbedding e).injective ha
      change (⟨a.val, _⟩ : capAttachmentOriginalPiece x d G) =
        capAttachmentOriginalPoint x d G p at eq
      have hv := congrArg Subtype.val eq
      exact Hr.mp (hv ▸ a.property)
    · intro h
      exact ⟨⟨(capAttachmentOriginalPoint x d G p).val, Hr.mpr h⟩, rfl⟩

#print axioms ct01_current_outgoing_product_closed_membership
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingClosedMembership
