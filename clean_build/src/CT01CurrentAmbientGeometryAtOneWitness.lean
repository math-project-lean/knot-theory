import CT01CurrentOpenCoverAtOneWitness
import CT01CurrentFixedClockSeamHomeomorph

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientGeometryAtOneWitness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCapsAndCompactAtOneClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedSuppliedClockRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCapsCompactRetainedAtOneClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOpenCoverAtOneWitness
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
attribute [local instance] quotientTopology
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "X" => ActualTwoCapAttachment x d G
local notation "Cps" => ct01CompactBothCapsInsertion x d G
local notation "Ret" => ct01CompactRetainedInsertion x d G
local notation "M" => capAttachmentOriginalPiece x d G

/-- Attach the literal compact seam homeomorphism to the existing ambient clock witness. -/
theorem ct01_current_ambient_geometry_at_one_witness :
    ∃ t : T,
      (IsOpen (ambientRetainedOpen x d G) ∧ IsOpen (ambientCapsOpen x d G) ∧
        ambientRetainedOpen x d G ∪ ambientCapsOpen x d G = univ) ∧
      outgoingCappedCore x d t.val = closedBall (0:E4) (Real.sqrt (1-t.val)) ∧
      CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1) ∧
      CT01ExactBallRetracts (ct01IncomingClockCore x d t.val) (ct01IncomingClockCore_sub x d t) ∧
      range (Cps t) ∪ range (Ret t) = (univ : Set X) ∧
      range (Cps t) ∩ range (Ret t) = range (ct01OriginalCompactSeam x d G t) ∧
      (letI := actualAmbientTopology x d G
       let W := originalClosedTruncation x d (2+t.val)
       let i := ct01_sharedClockRetainedInclusion x d G t
       ∃ (r : C(M,W)) (H : C(unitInterval × M,M)), Function.LeftInverse r i ∧
         (∀ p,H (0,p) = p) ∧ (∀ p,H (1,p) = i (r p)) ∧ (∀ u p,H (u,i p) = i p)) ∧
      ∃ seam : (UnitS3 ⊕ UnitS3) ≃ₜ ↥(range (Cps t) ∩ range (Ret t)),
        ∀ p, (seam p).val = ct01OriginalCompactSeam x d G t p := by
  obtain ⟨t,hopen,hball,hout,hin,hcover,hseam,hret⟩ :=
    ct01_current_open_cover_at_one_witness x d G
  exact ⟨t,hopen,hball,hout,hin,hcover,hseam,hret,
    ct01_actual_compact_seam_homeomorph x d G t,
    ct01_actual_compact_seam_homeomorph_readback x d G t⟩

#print axioms ct01_current_ambient_geometry_at_one_witness

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientGeometryAtOneWitness
