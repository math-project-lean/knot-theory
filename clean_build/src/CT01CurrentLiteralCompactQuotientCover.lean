import CT01CurrentLiteralQuotientCompactSeam
import CT01CurrentIncomingCoreOrEarlier
import CT01CurrentRetainedLaterInCollar

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCollarIdentification SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPointCoreClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingCoreOrEarlier
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedLaterInCollar

attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => (actualTwoCapOverlap x d G)
local notation "X" => ActualTwoCapAttachment x d G

/-- At any supplied physical width the actual compact insertions cover
the original quotient. This does not select a historical width. -/
theorem ct01_actual_compact_common_clock_cover (t : T) :
    range (ct01CompactBothCapsInsertion x d G t) ∪ range (ct01CompactRetainedInsertion x d G t) =
      (univ : Set X) := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨q,rfl⟩ := collarQuotient_surjective e y
  rcases q with (q|q)|q
  · rcases outgoingBall_compact_or_collar x d t.val t.property.2 q with h | ⟨p,hp,eq⟩
    · exact Or.inl ⟨Sum.inl ⟨q.val,h⟩,rfl⟩
    · have hh : (capAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+t.val) := by
        change actualAttachedTime d.disk (actualOriginalSidePoint x d G true p).val ≤ 2+t.val
        rw [originalBand_clock]
        linarith
      refine Or.inr ⟨⟨_,hh⟩,?_⟩
      change rightInclusion e (capAttachmentOriginalPoint x d G p) = outgoingInclusion x d G q
      rw [←eq]
      exact (actualTwoCapAttachment_outgoing_identification x d G p).symm
  · rcases ct01_actual_incoming_core_or_earlier x d t q with h | ⟨p,hp,eq⟩
    · exact Or.inl ⟨Sum.inr ⟨q.val,h⟩,rfl⟩
    · have hh : (incomingAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+t.val) := by
        change actualAttachedTime d.disk (actualOriginalSidePoint x d G false p).val ≤ 2+t.val
        rw [originalBand_clock]
        linarith
      refine Or.inr ⟨⟨_,hh⟩,?_⟩
      change rightInclusion e (incomingAttachmentOriginalPoint x d G p) = incomingInclusion x d G q
      rw [←eq]
      exact (actualTwoCapAttachment_incoming_identification x d G p).symm
  · by_cases h : q.val ∈ originalClosedTruncation x d (2+t.val)
    · exact Or.inr ⟨⟨q.val,h⟩,rfl⟩
    · have hh : 2+t.val < actualAttachedTime d.disk q.val := lt_of_not_ge h
      obtain ⟨s,p,tp,eq⟩ := ct01_actual_retained_later_in_collar x d G t q hh
      cases s
      · have hp := (ct01_actual_incoming_point_core_iff x d t.val p).mpr tp.le
        have qeq : incomingAttachmentOriginalPoint x d G p = q := eq
        refine Or.inl ⟨Sum.inr ⟨(incomingAttachmentCapPoint x d p).val,hp⟩,?_⟩
        exact (actualTwoCapAttachment_incoming_identification x d G p).trans (congrArg (rightInclusion e) qeq)
      · have hp := (ct01_actual_outgoing_point_core_iff x d t.val p).mpr tp.le
        have qeq : capAttachmentOriginalPoint x d G p = q := eq
        refine Or.inl ⟨Sum.inl ⟨(capAttachmentCapPoint x d p).val,hp⟩,?_⟩
        exact (actualTwoCapAttachment_outgoing_identification x d G p).trans (congrArg (rightInclusion e) qeq)

#print axioms ct01_actual_compact_common_clock_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover
