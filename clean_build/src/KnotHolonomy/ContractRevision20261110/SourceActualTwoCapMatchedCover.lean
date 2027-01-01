import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
import KnotHolonomy.ContractRevision20261110.SourceActualCapSameMatchingWidth

/-! The already constructed cap metric has one fixed matching neighborhood V.
The existing compact-boundary theorem supplies its uniform width.  Here that
SAME width is used on the SAME two-cap quotient, including its divisor, and
on the literal divisor complement.  Any later positive smaller width is
allowed, so the incoming and outgoing collars can use their common minimum.
No new quotient or original physical point is chosen. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMatchedCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapShrunkCover SourceActualCapSameMatchingWidth

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

/-- The refined overlap has the original collar parameter and actual time.
This includes points on the divisor. -/
theorem twoCap_outgoing_refined_overlap (beta : ℝ)
    (p : capAttachmentBall x d) (q : retainedOriginalOpen x d G beta)
    (hpq : leftInclusion (actualTwoCapOverlap x d G) (.inl p) =
      retainedOriginalInclusion x d G beta q) :
    ∃ a : UnitS3 × capAttachmentTimeOpen x d,
      a.2.val < beta ∧ capAttachmentCapPoint x d a = p ∧
        capAttachmentOriginalPoint x d G a = q.val := by
  obtain ⟨hp,he⟩ := (left_right_eq_iff (actualTwoCapOverlap x d G) (.inl p) q.val).mp hpq
  rw [actualTwoCapOverlap_source] at hp
  obtain ⟨a,ha⟩ := hp
  cases a with
  | inl a =>
      have ha' : capAttachmentCapPoint x d a = p := Sum.inl.inj ha
      have hb : capAttachmentOriginalPoint x d G a = q.val := by
        exact (actualTwoCapOverlap_on x d G (.inl a)).symm.trans
          ((congrArg (actualTwoCapOverlap x d G) ha).trans he)
      refine ⟨a,?_,ha',hb⟩
      apply (outgoing_parameter_mem_retained_iff x d G beta a).mp
      rw [hb]
      exact q.property
  | inr a =>
      change Sum.inr (incomingAttachmentCapPoint x d a) = Sum.inl p at ha
      cases ha

/-- Matching the already selected V is compatible with the whole original
two-cap quotient.  The width is chosen only after V, before any point. -/
theorem exists_sameV_twoCap_refinement
    (V : TopologicalSpace.Opens ClosedBall4)
    (hV : ∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V) :
    ∃ beta : ℝ, 0 < beta ∧ beta < capAttachmentWidth x d ∧
      (∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
        range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) ∪
          range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) ∪
            range (retainedOriginalInclusion x d G gamma) = univ) ∧
      (∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
        range (outgoingComplementInclusion x d G) ∪
          range (incomingComplementInclusion x d G) ∪
            range (retainedOriginalComplementInclusion x d G gamma) = univ) ∧
      (∀ gamma : ℝ, gamma ≤ beta →
        ∀ (p : capAttachmentBall x d) (q : retainedOriginalOpen x d G gamma),
        leftInclusion (actualTwoCapOverlap x d G) (.inl p) =
          retainedOriginalInclusion x d G gamma q →
        p.val ∈ (Subtype.val : ClosedBall4 → E4) '' (V : Set ClosedBall4)) ∧
      (∀ gamma : ℝ, gamma ≤ beta →
        ∀ (p : outgoingComplementOpen x d)
          (q : retainedOriginalComplementOpen x d G gamma),
        outgoingComplementInclusion x d G p =
          retainedOriginalComplementInclusion x d G gamma q →
        p.val.val ∈ (Subtype.val : ClosedBall4 → E4) '' (V : Set ClosedBall4)) := by
  obtain ⟨beta,hbeta,hsmall,hmatch⟩ := exists_sameV_uniform_closed_collar_width x d V hV
  have hout : ∀ gamma : ℝ, gamma ≤ beta →
      ∀ (p : capAttachmentBall x d) (q : retainedOriginalOpen x d G gamma),
      leftInclusion (actualTwoCapOverlap x d G) (.inl p) =
        retainedOriginalInclusion x d G gamma q →
      p.val ∈ (Subtype.val : ClosedBall4 → E4) '' (V : Set ClosedBall4) := by
    intro gamma hgamma p q hpq
    obtain ⟨a,ha,hp,_⟩ := twoCap_outgoing_refined_overlap x d G gamma p q hpq
    rw [←hp]
    exact hmatch a.1 a.2.val a.2.property.1.le (ha.le.trans hgamma)
  refine ⟨beta,hbeta,hsmall,?_,?_,hout,?_⟩
  · intro gamma hgamma _
    exact actualTwoCap_shrunk_three_piece_cover x d G gamma hgamma
  · intro gamma hgamma _
    exact complement_shrunk_three_piece_cover x d G gamma hgamma
  · intro gamma hgamma p q hpq
    let q' : retainedOriginalOpen x d G gamma := ⟨q.val.val,q.property⟩
    exact hout gamma hgamma p.val q' (congrArg Subtype.val hpq)

#print axioms twoCap_outgoing_refined_overlap
#print axioms exists_sameV_twoCap_refinement
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMatchedCover
