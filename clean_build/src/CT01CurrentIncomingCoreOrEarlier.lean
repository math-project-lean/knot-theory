import CT01CurrentIncomingSuppliedClockCore

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingCoreOrEarlier
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "T" => capAttachmentTimeOpen x d
local notation "b" => capAttachmentWidth x d
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

/-- For any supplied physical clock, the literal incoming cap point is in
the closed core or it has the exact original earlier collar representative. -/
theorem ct01_actual_incoming_core_or_earlier (t : T) (q : incomingCapBall) :
    q.val ∈ ct01IncomingClockCore x d t.val ∨ ∃ p : UnitS3 × T, p.2.val < t.val ∧
      incomingAttachmentCapPoint x d p = q := by
  by_cases h : q.val ∈ ct01IncomingClockCore x d t.val
  · exact Or.inl h
  · right
    have hb : 0 < b := capAttachmentWidth_pos x d
    have b2 : 0 < 2*b := by positivity
    have dHalf : t.val/(2*b) < (1/2 : ℝ) := (div_lt_iff₀ b2).mpr (by
      have z := t.property.2
      linarith)
    have hnorm : 1 - t.val/(2*b) < ‖q.val‖ := by
      change ¬ q.val ∈ closedBall (0:V4) (1-t.val/(2*b)) at h
      simpa only [mem_closedBall,dist_zero_right,not_le] using h
    have hn : ‖q.val‖ < 1 := by simpa only [mem_ball,dist_zero_right]
      using (show q.val ∈ ball (0:V4) 1 from q.property)
    let y : incomingAnnulus := ⟨q.val,by
      change dist q.val (0:V4) ∈ Ioo (1/2:ℝ) 1
      rw [dist_zero_right]
      exact ⟨by linarith,hn⟩⟩
    let J := incomingCollarHomeomorph b hb
    let p := J.symm y
    have ht : p.2.val = 2*b*(1 - ‖q.val‖) := (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2.incomingOrdinary_inverse_values b hb y).2
    refine ⟨p,?_,Subtype.ext ?_⟩
    · rw [ht]
      have he : 1-‖q.val‖ < t.val/(2*b) := by linarith
      have hle := (lt_div_iff₀ b2).mp he
      nlinarith
    · exact congrArg (fun v : incomingAnnulus => v.val) (J.apply_symm_apply y)

#print axioms ct01_actual_incoming_core_or_earlier
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingCoreOrEarlier
