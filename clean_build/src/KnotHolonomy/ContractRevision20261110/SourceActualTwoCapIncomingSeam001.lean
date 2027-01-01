import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalMeasure001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricWindows001

/-!
Literal incoming/retained overlap on the same two-cap quotient. Equality
in that quotient supplies the actual incoming attachment parameter. Its
retained time bound supplies a single uniform outer collar before any
anchor, point, or tangent vector is considered. The physical point is
exactly the original point selected by the retained inverse.

This file supplies geometry for metric descent/gluing. No ordinary metric
is obtained by merely restricting the upstairs incoming ball tensor.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapIncomingSeam001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceActualCollarIdentification
open SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapPieceDiffeomorph001 SourceActualTwoCapMetricPieces001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricWindows001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (gamma : ℝ)

theorem actualIncomingOverlap_parameter (p : incomingComplementOpen)
    (q : originalComplementOpen x d S.completion)
    (h : incomingComplementInclusion x d S.completion p =
      originalComplementInclusion x d S.completion q) :
    ∃ t : UnitS3 × capAttachmentTimeOpen x d,
      incomingAttachmentCapPoint x d t = p.val ∧
      incomingAttachmentOriginalPoint x d S.completion t = q.val := by
  obtain ⟨hp,hq⟩ := (incoming_original_eq_iff x d S.completion p q).mp h
  rw [actualTwoCapOverlap_source] at hp
  obtain ⟨t,ht⟩ := hp
  cases t with
  | inl t =>
      change Sum.inl (capAttachmentCapPoint x d t) = Sum.inr p.val at ht
      cases ht
  | inr t =>
      have hp' : incomingAttachmentCapPoint x d t = p.val := Sum.inr.inj ht
      refine ⟨t,hp',?_⟩
      exact (actualTwoCapOverlap_on x d S.completion (.inr t)).symm.trans
        ((congrArg (actualTwoCapOverlap x d S.completion) ht).trans hq)

theorem actualIncomingRetained_parameter (p : incomingComplementOpen)
    (q : retainedOriginalComplementOpen x d S.completion gamma)
    (h : incomingComplementInclusion x d S.completion p =
      retainedOriginalComplementInclusion x d S.completion gamma q) :
    ∃ t : UnitS3 × capAttachmentTimeOpen x d,
      incomingAttachmentCapPoint x d t = p.val ∧
      incomingAttachmentOriginalPoint x d S.completion t = q.val.val ∧ t.2.val < gamma := by
  obtain ⟨t,ht,hq⟩ := actualIncomingOverlap_parameter x d n S p q.val h
  refine ⟨t,ht,hq,?_⟩
  have hr := q.property
  change actualAttachedTime d.disk q.val.val.val < 2 + gamma at hr
  have hpoint : q.val.val.val = ASDGeometry.openEndMap false
      (t.1, capAttachmentShift x d t.2) := (congrArg Subtype.val hq).symm
  rw [hpoint, actualAttachedTime_openEnd_all] at hr
  change 2 + t.2.val < 2 + gamma at hr
  linarith

theorem actualIncomingRetained_outer (hgamma : gamma ≤ incomingMetricUniformWidth x d)
    (p : incomingComplementOpen)
    (q : retainedOriginalComplementOpen x d S.completion gamma)
    (h : incomingComplementInclusion x d S.completion p =
      retainedOriginalComplementInclusion x d S.completion gamma q) :
    p.val ∈ incomingMetricOuterCollar := by
  obtain ⟨t,ht,_,hsmall⟩ := actualIncomingRetained_parameter x d n S gamma p q h
  rw [←ht]
  exact incomingAttachment_smallTime_mem_outer x d t (lt_of_lt_of_le hsmall hgamma)

def actualIncomingRetainedOverlapOpen
    (a : retainedOriginalComplementOpen x d S.completion gamma) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    TopologicalSpace.Opens incomingComplementOpen := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact ⟨incomingComplementInclusion x d S.completion ⁻¹'
      (retainedPieceDiffeomorph x d S.completion gamma a).target,
    (retainedPieceDiffeomorph x d S.completion gamma a).open_target.preimage
      (incomingComplementInclusion_smooth x d S.completion).continuous⟩

def actualIncomingRetainedToRetained
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualIncomingRetainedOverlapOpen x d n S gamma a) :
    retainedOriginalComplementOpen x d S.completion gamma := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (retainedPieceDiffeomorph x d S.completion gamma a).symm
    (incomingComplementInclusion x d S.completion q.val)

theorem actualIncomingRetainedToRetained_smooth
    (a : retainedOriginalComplementOpen x d S.completion gamma) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualIncomingRetainedToRetained x d n S gamma a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (retainedPieceDiffeomorph x d S.completion gamma a).contMDiffOn_invFun.comp_contMDiff
    ((incomingComplementInclusion_smooth x d S.completion).comp contMDiff_subtype_val)
    (fun q => q.property)

theorem actualIncomingRetained_quotient
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualIncomingRetainedOverlapOpen x d n S gamma a) :
    incomingComplementInclusion x d S.completion q.val =
      retainedOriginalComplementInclusion x d S.completion gamma
        (actualIncomingRetainedToRetained x d n S gamma a q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact ((retainedPieceDiffeomorph x d S.completion gamma a).right_inv q.property).symm.trans
    (retainedPieceDiffeomorph_apply x d S.completion gamma a _)

def actualIncomingRetainedToCollar
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualIncomingRetainedOverlapOpen x d n S gamma a) : incomingOriginalMeasureCollarOpen x d :=
  ⟨q.val.val, by
    obtain ⟨t,ht,_⟩ := actualIncomingOverlap_parameter x d n S q.val
      (actualIncomingRetainedToRetained x d n S gamma a q).val
      (actualIncomingRetained_quotient x d n S gamma a q)
    exact ⟨⟨t,ht⟩,q.val.property⟩⟩

theorem actualIncomingRetainedToCollar_smooth
    (a : retainedOriginalComplementOpen x d S.completion gamma) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualIncomingRetainedToCollar x d n S gamma a) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingOriginalMeasureCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := incomingComplementOpen)).comp
    (contMDiff_subtype_val (U := actualIncomingRetainedOverlapOpen x d n S gamma a))

theorem actualIncomingRetainedToCollar_original
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualIncomingRetainedOverlapOpen x d n S gamma a) :
    incomingOriginalMeasurePoint x d S.completion (actualIncomingRetainedToCollar x d n S gamma a q) =
      actualRetainedOriginalPoint x d n S gamma
        (actualIncomingRetainedToRetained x d n S gamma a q) := by
  obtain ⟨t,ht,hq⟩ := actualIncomingOverlap_parameter x d n S q.val
    (actualIncomingRetainedToRetained x d n S gamma a q).val
    (actualIncomingRetained_quotient x d n S gamma a q)
  apply Subtype.ext
  change (actualIncomingOverlap x d S.completion q.val.val).val =
    (actualIncomingRetainedToRetained x d n S gamma a q).val.val.val
  rw [←ht,actualIncomingOverlap_on]
  exact congrArg Subtype.val hq

theorem actualIncomingRetainedToCollar_outer
    (hgamma : gamma ≤ incomingMetricUniformWidth x d)
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualIncomingRetainedOverlapOpen x d n S gamma a) :
    (actualIncomingRetainedToCollar x d n S gamma a q).val ∈ incomingMetricOuterCollar :=
  actualIncomingRetained_outer x d n S gamma hgamma q.val
    (actualIncomingRetainedToRetained x d n S gamma a q)
    (actualIncomingRetained_quotient x d n S gamma a q)

#print axioms actualIncomingOverlap_parameter
#print axioms actualIncomingRetained_outer
#print axioms actualIncomingRetainedToRetained_smooth
#print axioms actualIncomingRetainedToCollar_smooth
#print axioms actualIncomingRetainedToCollar_original
#print axioms actualIncomingRetainedToCollar_outer
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapIncomingSeam001
