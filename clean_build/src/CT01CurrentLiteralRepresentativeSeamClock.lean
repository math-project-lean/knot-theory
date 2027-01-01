import CT01CurrentOutgoingPointCoreClock
import CT01CurrentIncomingSuppliedClockCore
import GP031053QuotientCompact

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralRepresentativeSeamClock
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001 SourceActualCapInteriorCollar
open SourceActualCapSphereCollar SourceActualCapSphereCoordinates SourceActualCollarIdentification
open SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPointCoreClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d

/-- The retained and capped compact cores of the corresponding actual
side meet at exactly one common clock, without quotient endpoint slippage. -/
theorem ct01_actual_compact_side_seam_clock (δ : ℝ) (p : UnitS3 × T) :
    (((capAttachmentCapPoint x d p).val ∈ outgoingCappedCore x d δ) ∧
      (capAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+δ) ↔
        p.2.val = δ) ∧
    (((incomingAttachmentCapPoint x d p).val ∈ ct01IncomingClockCore x d δ) ∧
      (incomingAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+δ) ↔
        p.2.val = δ) := by
  refine ⟨?_,?_⟩
  · rw [ct01_actual_outgoing_point_core_iff]
    change (δ ≤ p.2.val ∧
      actualAttachedTime d.disk (Geometry.GP01.actualOriginalSidePoint x d G true p).val ≤ 2+δ) ↔ _
    rw [originalBand_clock]
    constructor
    · rintro ⟨h,g⟩; linarith
    · intro h; rw [h]; exact ⟨le_rfl,le_rfl⟩
  · rw [ct01_actual_incoming_point_core_iff]
    change (δ ≤ p.2.val ∧
      actualAttachedTime d.disk (Geometry.GP01.actualOriginalSidePoint x d G false p).val ≤ 2+δ) ↔ _
    rw [originalBand_clock]
    constructor
    · rintro ⟨h,g⟩; linarith
    · intro h; rw [h]; exact ⟨le_rfl,le_rfl⟩

#print axioms ct01_actual_compact_side_seam_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralRepresentativeSeamClock
