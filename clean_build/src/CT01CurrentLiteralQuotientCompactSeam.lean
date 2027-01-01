import CT01CurrentLiteralRepresentativeSeamClock
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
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
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "b" => capAttachmentWidth x d
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => (actualTwoCapOverlap x d G)
local notation "X" => ActualTwoCapAttachment x d G
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

def ct01CompactRetainedInsertion (t : T) (p : originalClosedTruncation x d (2+t.val)) : X :=
  rightInclusion e ⟨p.val,by
    change actualAttachedTime d.disk p.val < (1+b)+1
    have hh : actualAttachedTime d.disk p.val ≤ 2+t.val := p.property
    linarith [t.property.2]⟩

def ct01CompactBothCapsInsertion (t : T)
    (s : outgoingCappedCore x d t.val ⊕ ct01IncomingClockCore x d t.val) : X :=
  leftInclusion e (Sum.map
    (fun q : outgoingCappedCore x d t.val =>
      (⟨q.val,outgoingCappedCore_sub_ball x d t.val t.property.1 q.property⟩ : capAttachmentBall x d))
    (fun q : ct01IncomingClockCore x d t.val =>
      (⟨q.val,ct01IncomingClockCore_sub x d t q.property⟩ : incomingCapBall)) s)

def ct01OriginalCompactSeam (t : T) (s : UnitS3 ⊕ UnitS3) : X :=
  leftInclusion e (actualTwoCapPoint x d (Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s))

private theorem ct01_equal_representatives_parameter (a : actualTwoCapPieces x d)
    (r : capAttachmentOriginalPiece x d G) (h : leftInclusion e a = rightInclusion e r) :
    ∃ p : actualTwoCapParameters x d, actualTwoCapPoint x d p = a ∧ actualTwoCapOriginalPoint x d G p = r := by
  obtain ⟨hs,hr⟩ := (left_right_eq_iff e _ _).mp h
  rw [actualTwoCapOverlap_source] at hs
  obtain ⟨p,ha⟩ := hs
  refine ⟨p,ha,?_⟩
  rw [←ha,actualTwoCapOverlap_on] at hr
  exact hr

/-- Exact set of the compact overlap on the ACTUAL quotient: no sign
or membership is inferred merely from covering dimensions. -/
theorem ct01_actual_compact_intersection_eq_seam (t : T) :
    range (ct01CompactBothCapsInsertion x d G t) ∩ range (ct01CompactRetainedInsertion x d G t) =
      range (ct01OriginalCompactSeam x d G t) := by
  ext y
  constructor
  · rintro ⟨⟨a,ha⟩,⟨r,hr⟩⟩
    let j : actualTwoCapPieces x d := Sum.map
      (fun q : outgoingCappedCore x d t.val =>
        (⟨q.val,outgoingCappedCore_sub_ball x d t.val t.property.1 q.property⟩ : capAttachmentBall x d))
      (fun q : ct01IncomingClockCore x d t.val =>
        (⟨q.val,ct01IncomingClockCore_sub x d t q.property⟩ : incomingCapBall)) a
    let k : capAttachmentOriginalPiece x d G := ⟨r.val,by
      change actualAttachedTime d.disk r.val < (1+b)+1
      have H : actualAttachedTime d.disk r.val ≤ 2+t.val := r.property
      linarith [t.property.2]⟩
    obtain ⟨p,hj,hk⟩ := ct01_equal_representatives_parameter x d G j k (ha.trans hr.symm)
    rcases p with p|p
    · rcases a with a|a
      · have hh : capAttachmentCapPoint x d p = ⟨a.val,outgoingCappedCore_sub_ball x d t.val t.property.1 a.property⟩ :=
          Sum.inl.inj hj
        have H₁ : (capAttachmentCapPoint x d p).val ∈ outgoingCappedCore x d t.val := by rw [hh]; exact a.property
        have hh' : capAttachmentOriginalPoint x d G p = k := hk
        have H₂ : (capAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+t.val) := by
          rw [hh']; exact r.property
        have et := (ct01_actual_compact_side_seam_clock x d G t.val p).1.mp ⟨H₁,H₂⟩
        have ei : p = (p.1,t) := Prod.ext rfl (Subtype.ext et)
        refine ⟨Sum.inl p.1,?_⟩
        change leftInclusion e (actualTwoCapPoint x d (Sum.inl (p.1,t))) = y
        exact (congrArg (leftInclusion e ∘ actualTwoCapPoint x d ∘ Sum.inl) ei).symm.trans
          ((congrArg (leftInclusion e) hj).trans ha)
      · change Sum.inl (capAttachmentCapPoint x d p) =
          Sum.inr (⟨a.val,ct01IncomingClockCore_sub x d t a.property⟩ : incomingCapBall) at hj
        cases hj
    · rcases a with a|a
      · change Sum.inr (incomingAttachmentCapPoint x d p) =
          Sum.inl (⟨a.val,outgoingCappedCore_sub_ball x d t.val t.property.1 a.property⟩ : capAttachmentBall x d) at hj
        cases hj
      · have hh : incomingAttachmentCapPoint x d p = ⟨a.val,ct01IncomingClockCore_sub x d t a.property⟩ :=
          Sum.inr.inj hj
        have H₁ : (incomingAttachmentCapPoint x d p).val ∈ ct01IncomingClockCore x d t.val := by rw [hh]; exact a.property
        have hh' : incomingAttachmentOriginalPoint x d G p = k := hk
        have H₂ : (incomingAttachmentOriginalPoint x d G p).val ∈ originalClosedTruncation x d (2+t.val) := by
          rw [hh']; exact r.property
        have et := (ct01_actual_compact_side_seam_clock x d G t.val p).2.mp ⟨H₁,H₂⟩
        have ei : p = (p.1,t) := Prod.ext rfl (Subtype.ext et)
        refine ⟨Sum.inr p.1,?_⟩
        change leftInclusion e (actualTwoCapPoint x d (Sum.inr (p.1,t))) = y
        exact (congrArg (leftInclusion e ∘ actualTwoCapPoint x d ∘ Sum.inr) ei).symm.trans
          ((congrArg (leftInclusion e) hj).trans ha)
  · rintro ⟨s,rfl⟩
    rcases s with θ|θ
    · let p : UnitS3 × T := (θ,t)
      obtain ⟨A,B⟩ := (ct01_actual_compact_side_seam_clock x d G t.val p).1.mpr rfl
      refine ⟨⟨Sum.inl ⟨(capAttachmentCapPoint x d p).val,A⟩,rfl⟩,
        ⟨⟨(capAttachmentOriginalPoint x d G p).val,B⟩,?_⟩⟩
      exact (actualTwoCapAttachment_outgoing_identification x d G p).symm
    · let p : UnitS3 × T := (θ,t)
      obtain ⟨A,B⟩ := (ct01_actual_compact_side_seam_clock x d G t.val p).2.mpr rfl
      refine ⟨⟨Sum.inr ⟨(incomingAttachmentCapPoint x d p).val,A⟩,rfl⟩,
        ⟨⟨(incomingAttachmentOriginalPoint x d G p).val,B⟩,?_⟩⟩
      exact (actualTwoCapAttachment_incoming_identification x d G p).symm

#print axioms ct01_actual_compact_intersection_eq_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
