import CT01OutgoingCutCoreReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutShellReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualSeifertCap SourceActualIncomingUnknotCollar001
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentSurfaceCompactCoverPullback CT01CurrentLiteralQuotientCompactSeam
open CT01CurrentOutgoingPhysicalProductCollar CT01OutgoingFixedClockCapAvoidance
open CT01OutgoingCutCoreReadback
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "F" => ct01_current_outgoing_physical_collar_model x d G

/-- Every non-core point is in the genuine retained/outgoing overlap and has
strictly lower native clock, including points initially presented without a collar coordinate. -/
theorem outgoingAtCutCapDomain_complement_eq_low_shell
    (t : T) (u : outgoingParameterOpen x d) :
    u ∉ outgoingAtCutCapDomain x d G t ↔
      ∃ θ : Circle, ∃ s : T, s.val < t.val ∧ (F (θ,s)).val = u := by
  constructor
  · intro h
    let B : capAttachmentBall x d := ⟨(sourceCap x d).map u.val,u.property⟩
    let e := actualTwoCapOverlap x d G
    rcases outgoingBall_compact_or_collar x d t.val t.property.2 B with hc|⟨p,_,hp⟩
    · exact (h ((outgoingAtCutCapDomain_iff_actual_core x d G t u).mpr hc)).elim
    have hu : u ∈ outgoingMeetsRetained x d G := by
      change pushedOutgoingToFull x d G u ∈ range (retainedInDivisor x d G)
      rw [retainedInDivisor_range]
      refine ⟨capAttachmentOriginalPoint x d G p,?_⟩
      change rightInclusion e (capAttachmentOriginalPoint x d G p) = leftInclusion e (Sum.inl B)
      rw [←hp]
      exact (actualTwoCapAttachment_outgoing_identification x d G p).symm
    let q := (F).symm ⟨u,hu⟩
    have hq : F q = ⟨u,hu⟩ := (F).apply_symm_apply _
    have hv : (F (q.1,q.2)).val = u := congrArg Subtype.val hq
    refine ⟨q.1,q.2,lt_of_not_ge ?_,hv⟩
    intro ht
    apply h
    rw [←hv]
    exact (outgoingAtCutCapDomain_collar_iff x d G q.1 q.2 t).mpr ht
  · rintro ⟨θ,s,hlt,he⟩ h
    rw [←he] at h
    exact (not_le_of_gt hlt) ((outgoingAtCutCapDomain_collar_iff x d G θ s t).mp h)

#print axioms outgoingAtCutCapDomain_complement_eq_low_shell
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutShellReadback
