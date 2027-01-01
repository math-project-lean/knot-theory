import CT01CurrentOutgoingNativeRetraction
import CT01CurrentIncomingSuppliedClockCore

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentPairedNativeBallRetracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The two actual native cap balls admit strong retractions at one and the
same positive physical width. This cap-only result does not identify the
larger ambient packet's historical choice of clock. -/
theorem ct01_actual_caps_common_clock_retractions :
    ∃ t : capAttachmentTimeOpen x d,
      outgoingCappedCore x d t.val = closedBall (0:E4) (Real.sqrt (1-t.val)) ∧
      CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1) ∧
      CT01ExactBallRetracts (ct01IncomingClockCore x d t.val) (ct01IncomingClockCore_sub x d t) := by
  have bp : 0 < capAttachmentWidth x d := capAttachmentWidth_pos x d
  obtain ⟨δ,hd,hw,_h1,eq,hout⟩ := actualOutgoingCappedCore_stronglyRetracts x d
  let t : capAttachmentTimeOpen x d := ⟨δ,hd,by linarith⟩
  refine ⟨t,eq,hout,?_⟩
  let r : ℝ := 1 - t.val / (2 * capAttachmentWidth x d)
  have hr : 0 < r ∧ r < 1 := ct01IncomingClockCore_radius_bounds x d t
  obtain ⟨H,hleft,hzero,hone,hfixed⟩ :=
    ct01_native_ball_strong_retraction (V := E4) r hr.1 hr.2
  exact ⟨ct01BallCoreRetraction r hr.1,H,hleft,hzero,hone,hfixed⟩

#print axioms ct01_actual_caps_common_clock_retractions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentPairedNativeBallRetracts
