import CT01OutgoingFixedClockCapAvoidance
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutCoreReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualSeifertCap SourceActualIncomingUnknotCollar001
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031049 GP031050 GP031053
open CT01CurrentSurfaceCompactCoverPullback CT01CurrentLiteralQuotientCompactSeam
open CT01OutgoingFixedClockCapAvoidance
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d

/-- On the entire original outgoing surface parameter domain, the pulled-back support
is exactly the physical outgoing ball core condition, not just on collar coordinates. -/
theorem outgoingAtCutCapDomain_iff_actual_core (t : T) (u : outgoingParameterOpen x d) :
    u ∈ outgoingAtCutCapDomain x d G t ↔
      (sourceCap x d).map u.val ∈ outgoingCappedCore x d t.val := by
  let B : capAttachmentBall x d := ⟨(sourceCap x d).map u.val, u.property⟩
  let e := actualTwoCapOverlap x d G
  have rep : (pushedOutgoingToFull x d G u).val = leftInclusion e (.inl B) := by
    change outgoingInclusion x d G ((outgoingSurfaceHomeomorph x d) u).val = _
    rfl
  change (pushedOutgoingToFull x d G u).val ∈ range (ct01CompactBothCapsInsertion x d G t) ↔ _
  rw [rep]
  constructor
  · rintro ⟨a,ha⟩
    have eq := (leftInclusion_isOpenEmbedding e).injective ha
    cases a with
    | inl a =>
      change Sum.inl (⟨a.val, _⟩ : capAttachmentBall x d) = Sum.inl B at eq
      have hv := congrArg Subtype.val (Sum.inl.inj eq)
      change a.val = (sourceCap x d).map u.val at hv
      rw [← hv]
      exact a.property
    | inr a =>
      change Sum.inr (⟨a.val, _⟩ : incomingCapBall) = Sum.inl B at eq
      cases eq
  · intro hu
    exact ⟨.inl ⟨(sourceCap x d).map u.val, hu⟩,rfl⟩

#print axioms outgoingAtCutCapDomain_iff_actual_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutCoreReadback
