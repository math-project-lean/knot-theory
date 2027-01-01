import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMatchedCover

/-!
NEW CANDIDATE, UNBUILT. A literal full-space physical image equality for
the SAME outgoing/retained overlap. The original actual collar parameter
and original ambient point are retained, including the divisor. No measure,
measurable selector, generic consistency supplier or metric is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function

namespace KnotHolonomy.ContractRevision20261110.SourceActualOutgoingRefinedPhysicalImage002
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMatchedCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

def outgoingRefinedOriginalImage (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) : Set (Completion.Ambient d.disk) :=
  {z | ∃ a : UnitS3 × capAttachmentTimeOpen x d,
    a.2.val < gamma ∧
      leftInclusion (actualTwoCapOverlap x d G) (.inl (capAttachmentCapPoint x d a)) ∈ A ∧
      (capAttachmentOriginalPoint x d G a).val = z}

theorem retainedOutgoingPhysicalImage_eq (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) :
    (fun q : retainedOriginalOpen x d G gamma => q.val.val) ''
      ((retainedOriginalInclusion x d G gamma) ⁻¹'
        (A ∩ range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl))) =
      outgoingRefinedOriginalImage x d G gamma A := by
  ext z
  constructor
  · rintro ⟨q, ⟨hA, p, hp⟩, rfl⟩
    change leftInclusion (actualTwoCapOverlap x d G) (.inl p) =
      retainedOriginalInclusion x d G gamma q at hp
    obtain ⟨a, ha, hcap, horiginal⟩ :=
      twoCap_outgoing_refined_overlap x d G gamma p q hp
    refine ⟨a, ha, ?_, ?_⟩
    · rw [hcap, hp]
      exact hA
    · exact congrArg Subtype.val horiginal
  · rintro ⟨a, ha, hA, hz⟩
    let q : retainedOriginalOpen x d G gamma :=
      ⟨capAttachmentOriginalPoint x d G a,
        (outgoing_parameter_mem_retained_iff x d G gamma a).mpr ha⟩
    have he : leftInclusion (actualTwoCapOverlap x d G)
        (.inl (capAttachmentCapPoint x d a)) =
          retainedOriginalInclusion x d G gamma q := by
      apply (left_right_eq_iff (actualTwoCapOverlap x d G)
        (.inl (capAttachmentCapPoint x d a)) q.val).mpr
      constructor
      · rw [actualTwoCapOverlap_source]
        exact ⟨.inl a, rfl⟩
      · exact actualTwoCapOverlap_on x d G (.inl a)
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · exact he ▸ hA
    · exact ⟨capAttachmentCapPoint x d a, he⟩
    · exact hz

#print axioms retainedOutgoingPhysicalImage_eq
end KnotHolonomy.ContractRevision20261110.SourceActualOutgoingRefinedPhysicalImage002
