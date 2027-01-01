import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMatchedCover
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricWindows001

/-!
Full ambient overlap in the SAME two-cap quotient, including the divisor.
The retained time cut supplies a uniform incoming outer-collar bound.
No off-axis replacement of X and no variable anchor are used.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261111.SourceActualTwoCapFullMeasureOverlap001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover SourceActualIncomingMetricWindows001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

theorem twoCap_incoming_refined_overlap (gamma : ℝ)
    (p : incomingCapBall) (q : retainedOriginalOpen x d G gamma)
    (hpq : leftInclusion (actualTwoCapOverlap x d G) (.inr p) =
      retainedOriginalInclusion x d G gamma q) :
    ∃ a : UnitS3 × capAttachmentTimeOpen x d,
      a.2.val < gamma ∧ incomingAttachmentCapPoint x d a = p ∧
        incomingAttachmentOriginalPoint x d G a = q.val := by
  obtain ⟨hp,he⟩ := (left_right_eq_iff (actualTwoCapOverlap x d G) (.inr p) q.val).mp hpq
  rw [actualTwoCapOverlap_source] at hp
  obtain ⟨a,ha⟩ := hp
  cases a with
  | inl a =>
      change Sum.inl (capAttachmentCapPoint x d a) = Sum.inr p at ha
      cases ha
  | inr a =>
      have ha' : incomingAttachmentCapPoint x d a = p := Sum.inr.inj ha
      have hb : incomingAttachmentOriginalPoint x d G a = q.val := by
        exact (actualTwoCapOverlap_on x d G (.inr a)).symm.trans
          ((congrArg (actualTwoCapOverlap x d G) ha).trans he)
      refine ⟨a,?_,ha',hb⟩
      apply (incoming_parameter_mem_retained_iff x d G gamma a).mp
      rw [hb]
      exact q.property

theorem twoCap_incoming_refined_outer (gamma : ℝ)
    (hgamma : gamma ≤ incomingMetricUniformWidth x d)
    (p : incomingCapBall) (q : retainedOriginalOpen x d G gamma)
    (hpq : leftInclusion (actualTwoCapOverlap x d G) (.inr p) =
      retainedOriginalInclusion x d G gamma q) :
    p ∈ incomingMetricOuterCollar := by
  obtain ⟨a,ha,hp,_⟩ := twoCap_incoming_refined_overlap x d G gamma p q hpq
  rw [← hp]
  exact incomingAttachment_smallTime_mem_outer x d a (lt_of_lt_of_le ha hgamma)

#print axioms twoCap_incoming_refined_overlap
#print axioms twoCap_incoming_refined_outer
end KnotHolonomy.ContractRevision20261111.SourceActualTwoCapFullMeasureOverlap001
