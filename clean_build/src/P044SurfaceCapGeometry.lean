import P044SurfaceExtensionLaws

/-! The literal two cap/original surface intersection lies strictly beyond
the actual original reference-flat threshold, on both signed ends.  This
uses the actual gluing equality and the unchanged time 2+s. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031047 GP031050 GP031052
open _root_.Topology
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

theorem cap_original_intersection_gt_two
    (c : actualTwoCapPieces x d)
    (r : capAttachmentOriginalPiece x d S.completion)
    (h : leftInclusion (actualTwoCapOverlap x d S.completion) c =
      rightInclusion (actualTwoCapOverlap x d S.completion) r) :
    2 < actualAttachedTime d.disk r.val := by
  obtain ⟨hc, he⟩ := (left_right_eq_iff _ _ _).mp h
  rw [actualTwoCapOverlap_source] at hc
  obtain ⟨t, ht⟩ := hc
  have hr : actualTwoCapOriginalPoint x d S.completion t = r := by
    rw [← actualTwoCapOverlap_on x d S.completion t, ht]
    exact he
  rw [← hr]
  rcases t with t | t
  · change 2 < actualAttachedTime d.disk
      (openEndMap (d := d.disk) true (t.1, capAttachmentShift x d t.2))
    rw [actualAttachedTime_openEnd_all]
    change 2 < 2 + t.2.val
    linarith [t.2.property.1]
  · change 2 < actualAttachedTime d.disk
      (openEndMap (d := d.disk) false (t.1, capAttachmentShift x d t.2))
    rw [actualAttachedTime_openEnd_all]
    change 2 < 2 + t.2.val
    linarith [t.2.property.1]

/-- Every retained preimage of a cap point is in the actual strict
original reference-flat region.  No time-flatness assumption occurs. -/
theorem retained_cap_intersection_strict_tail
    (z : Retained x d n S) (c : actualTwoCapPieces x d)
    (h : (retainedInDivisor x d S.completion z).val =
      leftInclusion (actualTwoCapOverlap x d S.completion) c) :
    1 < actualAttachedTime d.disk (Completion.surfaceMap d.disk z.val) := by
  have hc : leftInclusion (actualTwoCapOverlap x d S.completion) c =
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (originalSurfacePointInPiece x d S.completion z) := h.symm
  have ht := cap_original_intersection_gt_two x d n S c
    (originalSurfacePointInPiece x d S.completion z) hc
  change 2 < actualAttachedTime d.disk (Completion.surfaceMap d.disk z.val) at ht
  linarith

#print axioms cap_original_intersection_gt_two
#print axioms retained_cap_intersection_strict_tail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceExtension
