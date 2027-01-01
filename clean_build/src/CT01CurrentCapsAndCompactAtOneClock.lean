import CT01CurrentPairedNativeBallRetracts
import CT01CurrentLiteralCompactQuotientCover

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCapsAndCompactAtOneClock
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentPairedNativeBallRetracts
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "X" => ActualTwoCapAttachment x d G
local notation "Cps" => ct01CompactBothCapsInsertion x d G
local notation "Ret" => ct01CompactRetainedInsertion x d G

/-- One witness from the exact paired native caps supplies the clock to
both compact quotient statements. No second clock is selected. -/
theorem ct01_current_native_caps_and_compact_quotient_at_one_clock :
    ∃ t : T,
      outgoingCappedCore x d t.val = closedBall (0:E4) (Real.sqrt (1-t.val)) ∧
      CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1) ∧
      CT01ExactBallRetracts (ct01IncomingClockCore x d t.val) (ct01IncomingClockCore_sub x d t) ∧
      range (Cps t) ∪ range (Ret t) = (univ : Set X) ∧
      range (Cps t) ∩ range (Ret t) = range (ct01OriginalCompactSeam x d G t) := by
  obtain ⟨t,hball,hout,hin⟩ := ct01_actual_caps_common_clock_retractions x d
  exact ⟨t,hball,hout,hin,ct01_actual_compact_common_clock_cover x d G t,
    ct01_actual_compact_intersection_eq_seam x d G t⟩

#print axioms ct01_current_native_caps_and_compact_quotient_at_one_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCapsAndCompactAtOneClock
