import CT01CurrentCompactSeamDivisorLabels
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSourceCompactIntersectionLiteralCircles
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
local notation "T" => capAttachmentTimeOpen x d
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCompactSeamDivisorLabels
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open KnotHolonomy.Unknotting.KnotType
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G

/-- Source order is incoming/outgoing; ambient seam order is outgoing/incoming. -/
def ct01CurrentSourceCircleLabels : Circle ⊕ Circle → UnitS3 ⊕ UnitS3
  | .inl θ => .inr (_root_.KnotHolonomy.Unknotting.KnotType.unknotRepresentative θ)
  | .inr θ => .inl (d.representative θ)

def ct01CurrentPhysicalSourceCircles (t : T) (s : Circle ⊕ Circle) : Y :=
  ⟨ct01OriginalCompactSeam x d G t (ct01CurrentSourceCircleLabels x d s), by
    cases s with
    | inl θ =>
      exact (ct01_incoming_compact_seam_mem_divisor_iff x d G t _).mpr ⟨θ, rfl⟩
    | inr θ =>
      exact (ct01_outgoing_compact_seam_mem_divisor_iff x d G t _).mpr ⟨θ, rfl⟩⟩

theorem ct01_actual_physical_compact_intersection_eq_literal_circles (t : T) :
    (Subtype.val : Y → X) ⁻¹'
      (range (ct01CompactBothCapsInsertion x d G t) ∩
        range (ct01CompactRetainedInsertion x d G t)) =
      range (ct01CurrentPhysicalSourceCircles x d G t) := by
  rw [ct01_actual_compact_intersection_eq_seam]
  ext y
  constructor
  · rintro ⟨p, hp⟩
    have h : ct01OriginalCompactSeam x d G t p ∈ quotientPhysicalDivisor x d G :=
      hp.symm ▸ y.property
    cases p with
    | inl p =>
      obtain ⟨θ, hθ⟩ := (ct01_outgoing_compact_seam_mem_divisor_iff x d G t p).mp h
      refine ⟨Sum.inr θ, Subtype.ext ?_⟩
      change ct01OriginalCompactSeam x d G t (Sum.inl (d.representative θ)) = y.val
      rw [hθ, hp]
    | inr p =>
      obtain ⟨θ, hθ⟩ := (ct01_incoming_compact_seam_mem_divisor_iff x d G t p).mp h
      refine ⟨Sum.inl θ, Subtype.ext ?_⟩
      change ct01OriginalCompactSeam x d G t
        (Sum.inr (_root_.KnotHolonomy.Unknotting.KnotType.unknotRepresentative θ)) = y.val
      rw [hθ, hp]
  · rintro ⟨s, rfl⟩
    exact ⟨ct01CurrentSourceCircleLabels x d s, rfl⟩

#print axioms ct01_actual_physical_compact_intersection_eq_literal_circles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSourceCompactIntersectionLiteralCircles
