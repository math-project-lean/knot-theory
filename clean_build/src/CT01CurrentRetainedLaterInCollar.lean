import GP031053QuotientCompact

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedLaterInCollar
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCollarIdentification SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "b" => capAttachmentWidth x d

/-- The actual retained point above the caller's closed truncation clock
has its original collar representative at a strictly later clock. -/
theorem ct01_actual_retained_later_in_collar (t : T) (q : capAttachmentOriginalPiece x d G)
    (hq : 2+t.val < actualAttachedTime d.disk q.val) :
    ∃ (s : Bool) (p : UnitS3 × T), t.val < p.2.val ∧ actualOriginalSidePoint x d G s p = q := by
  have rpos : 0 < actualAttachedTime d.disk q.val := by linarith [t.property.1]
  obtain ⟨s,a,ha⟩ := exists_actualOpenEnd_of_attachedTime_pos d.disk q.val rpos
  have ht : actualAttachedTime d.disk q.val = a.2.val := by rw [←ha,actualAttachedTime_openEnd_all]
  have hcut : actualAttachedTime d.disk q.val < (1+b)+1 := q.property
  let v : T := ⟨a.2.val-2,by constructor <;> linarith [t.property.1]⟩
  have ha' : actualShiftedAttachmentParameter x d (a.1,v) = a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change 2 + (a.2.val-2) = a.2.val
      ring
  refine ⟨s,(a.1,v),by change t.val < a.2.val-2; linarith,Subtype.ext ?_⟩
  rw [actualOriginalSidePoint_value]
  change ASDGeometry.openEndMap s (actualShiftedAttachmentParameter x d (a.1,v)) = _
  rw [ha']
  exact ha

#print axioms ct01_actual_retained_later_in_collar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedLaterInCollar
