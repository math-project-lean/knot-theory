import CT01CurrentLiteralQuotientCompactSeam
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCompactSeamDivisorLabels
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralRepresentativeSeamClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "b" => capAttachmentWidth x d
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => (actualTwoCapOverlap x d G)
local notation "X" => ActualTwoCapAttachment x d G
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

/-- The outgoing point of the literal original compact seam is physical
exactly when its sphere label comes from the original outgoing circle. -/
theorem ct01_outgoing_compact_seam_mem_divisor_iff (t : T) (p : UnitS3) :
    ct01OriginalCompactSeam x d G t (Sum.inl p) ∈ quotientPhysicalDivisor x d G ↔
      p ∈ range d.representative := by
  change Sum.inl (Sum.inl (capAttachmentCapPoint x d (p,t))) ∈
    (collarQuotient e) ⁻¹' quotientPhysicalDivisor x d G ↔ _
  rw [physicalDivisor_quotient_preimage]
  change (_root_.KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorCollar.capInteriorCollarDiffeomorph x d (capAttachmentParameter x d (p,t))).val ∈
    _root_.KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap.sourceCapDivisor x d ↔ p ∈ range d.representative
  exact _root_.KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorCollar.capInteriorCollar_divisor_iff x d (capAttachmentParameter x d (p,t))

/-- The incoming point of that same seam is physical exactly when its
sphere label comes from the original incoming unknot circle. -/
theorem ct01_incoming_compact_seam_mem_divisor_iff (t : T) (p : UnitS3) :
    ct01OriginalCompactSeam x d G t (Sum.inr p) ∈ quotientPhysicalDivisor x d G ↔
      p ∈ range _root_.KnotHolonomy.Unknotting.KnotType.unknotRepresentative := by
  change Sum.inl (Sum.inr (incomingAttachmentCapPoint x d (p,t))) ∈
    (collarQuotient e) ⁻¹' quotientPhysicalDivisor x d G ↔ _
  rw [physicalDivisor_quotient_preimage]
  change incomingCapPoint (capAttachmentWidth x d) (capAttachmentWidth_pos x d) (p,t) ∈
    incomingCapDivisor ↔ p ∈ range _root_.KnotHolonomy.Unknotting.KnotType.unknotRepresentative
  exact incomingCapPoint_divisor_iff _ (capAttachmentWidth_pos x d) _

#print axioms ct01_outgoing_compact_seam_mem_divisor_iff
#print axioms ct01_incoming_compact_seam_mem_divisor_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCompactSeamDivisorLabels
