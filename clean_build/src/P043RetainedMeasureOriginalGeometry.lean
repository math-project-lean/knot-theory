import P043OutgoingSameBSeamGeometry
import P043IncomingSameBSeamGeometry
import P043GlobalAddedChartData
import P043OutgoingCapMetricReadback
import P043EuclideanMetricPullback

/-! Preserved helper: P043GlobalRetainedMeasureGeometry. -/
section P043GlobalRemainingGeometryAssemblyPart1


/-! The literal intersection of a cap image with the retained beta region
is the actual finite collar slice. The proof uses the original quotient
relation; there is no coverage or seam assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasureGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open GG39bOriginalNative GG39bOriginalSeam
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem outgoing_intersection (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    actualMeasureOutgoing x d S.completion ∩
      range (retainedOriginalInclusion x d S.completion epsilon)=
    range (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon hsmall) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨c,rfl⟩,⟨q,hq⟩⟩
    have hg : leftInclusion (actualTwoCapOverlap x d S.completion) (.inl c)=
        copy x d n S q.val := hq.symm
    have hs := ((left_right_eq_iff (actualTwoCapOverlap x d S.completion) (.inl c) q.val).mp hg).1
    rw [actualTwoCapOverlap_source] at hs
    obtain ⟨a,ha⟩ := hs
    have hq' : actualTwoCapOriginalPoint x d S.completion a=q.val := by
      apply (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
      exact (seam_exact x d n S a).symm.trans
        ((congrArg (leftInclusion (actualTwoCapOverlap x d S.completion)) ha).trans hg)
    have hm := q.property
    rw [←hq'] at hm
    cases a with
    | inl a =>
      have ht := (outgoing_parameter_mem_retained_iff x d S.completion epsilon a).mp hm
      refine ⟨(a.1,⟨a.2.val,a.2.property.1,ht⟩),?_⟩
      change P043OutgoingSameBSeamGeometry.capInclusion x d n S
        (capAttachmentCapPoint x d a)=P043OutgoingSameBSeamGeometry.capInclusion x d n S c
      exact congrArg _ (Sum.inl.inj ha)
    | inr a =>
      change Sum.inr (incomingAttachmentCapPoint x d a)=Sum.inl c at ha
      cases ha
  · intro p hp
    exact ⟨P043OutgoingSameBSeamGeometry.compact_range_outgoing x d n S epsilon hsmall hp,
      P043OutgoingSameBSeamGeometry.compact_range_retained x d n S epsilon hsmall hp⟩

theorem incoming_intersection (epsilon : ℝ) (hsmall : epsilon≤capAttachmentWidth x d) :
    actualMeasureIncoming x d S.completion ∩
      range (retainedOriginalInclusion x d S.completion epsilon)=
    range (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon hsmall) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨c,rfl⟩,⟨q,hq⟩⟩
    have hg : leftInclusion (actualTwoCapOverlap x d S.completion) (.inr c)=
        copy x d n S q.val := hq.symm
    have hs := ((left_right_eq_iff (actualTwoCapOverlap x d S.completion) (.inr c) q.val).mp hg).1
    rw [actualTwoCapOverlap_source] at hs
    obtain ⟨a,ha⟩ := hs
    have hq' : actualTwoCapOriginalPoint x d S.completion a=q.val := by
      apply (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
      exact (seam_exact x d n S a).symm.trans
        ((congrArg (leftInclusion (actualTwoCapOverlap x d S.completion)) ha).trans hg)
    have hm := q.property
    rw [←hq'] at hm
    cases a with
    | inl a =>
      change Sum.inl (capAttachmentCapPoint x d a)=Sum.inr c at ha
      cases ha
    | inr a =>
      have ht := (incoming_parameter_mem_retained_iff x d S.completion epsilon a).mp hm
      refine ⟨(a.1,⟨a.2.val,a.2.property.1,ht⟩),?_⟩
      change P043IncomingSameBSeamGeometry.capInclusion x d n S
        (incomingAttachmentCapPoint x d a)=P043IncomingSameBSeamGeometry.capInclusion x d n S c
      exact congrArg _ (Sum.inr.inj ha)
  · intro p hp
    exact ⟨P043IncomingSameBSeamGeometry.compact_range_incoming x d n S epsilon hsmall hp,
      P043IncomingSameBSeamGeometry.compact_range_retained x d n S epsilon hsmall hp⟩

#print axioms outgoing_intersection
#print axioms incoming_intersection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasureGeometry

end
end P043GlobalRemainingGeometryAssemblyPart1

