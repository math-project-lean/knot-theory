import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAssociatedSeam

/-!
The outgoing seam fiber map lies over the SAME geometric overlap used
to construct the two-cap quotient.  Its point and boundary maps are
smooth because they are literally the existing collar diffeomorphism
and the original end boundary projection.  The preferred covering sheet
does not enter their values or their derivatives.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapSeamGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 ASDAdjoint FloerObjects
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapComplement SourceActualTwoCapAssociatedSeam
open SourceActualTwoCapCollarGaugeReadback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def actualOutgoingSeamInteriorPoint (q : ActualOutgoingSeam x d) : capInteriorCollarOpen x d :=
  ⟨q.val.val.val,q.property⟩

theorem actualOutgoingSeamInteriorPoint_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ (actualOutgoingSeamInteriorPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentBall x d)).comp
    ((contMDiff_subtype_val (U := outgoingComplementOpen x d)).comp
      (contMDiff_subtype_val (U := actualOutgoingSeamOpen x d)))

universe u
variable (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))

theorem actualOutgoingSeamOriginalPoint_smooth :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualOutgoingSeamOriginalPoint x d n S) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : ActualOutgoingSeam x d =>
        ((capOriginalCollarDiffeomorph x d S.completion (actualOutgoingSeamInteriorPoint x d q)).val).val) :=
    (contMDiff_subtype_val (U := actualEndOpen S.completion true)).comp
      ((contMDiff_subtype_val (U := capOriginalEndBand x d S.completion)).comp
        ((capOriginalCollarDiffeomorph x d S.completion).contMDiff.comp
          (actualOutgoingSeamInteriorPoint_smooth x d)))
  apply (ContMDiff.subtypeVal_comp_iff S.completion.complementOpen _).mp
  exact hs.congr (fun q => actualOutgoingSeamOriginalPoint_readback x d n S q)

theorem actualOutgoingOverlap_parameter (p : outgoingComplementOpen x d)
    (q : originalComplementOpen x d S.completion)
    (h : outgoingComplementInclusion x d S.completion p =
      originalComplementInclusion x d S.completion q) :
    ∃ t : UnitS3 × capAttachmentTimeOpen x d,
      capAttachmentCapPoint x d t = p.val ∧
      capAttachmentOriginalPoint x d S.completion t = q.val := by
  obtain ⟨hp,hq⟩ := (outgoing_original_eq_iff x d S.completion p q).mp h
  rw [actualTwoCapOverlap_source] at hp
  obtain ⟨t,ht⟩ := hp
  cases t with
  | inl t =>
      have hp' : capAttachmentCapPoint x d t = p.val := Sum.inl.inj ht
      refine ⟨t,hp',?_⟩
      exact (actualTwoCapOverlap_on x d S.completion (.inl t)).symm.trans
        ((congrArg (actualTwoCapOverlap x d S.completion) ht).trans hq)
  | inr t =>
      change Sum.inr (SourceActualIncomingAttachment001.incomingAttachmentCapPoint x d t) = Sum.inl p.val at ht
      cases ht

def actualOutgoingSeamOfOverlap (p : outgoingComplementOpen x d)
    (q : originalComplementOpen x d S.completion)
    (h : outgoingComplementInclusion x d S.completion p =
      originalComplementInclusion x d S.completion q) : ActualOutgoingSeam x d :=
  ⟨p,by
    obtain ⟨t,ht,_⟩ := actualOutgoingOverlap_parameter x d n S p q h
    change p.val.val ∈ capInteriorCollarOpen x d
    rw [← ht]
    exact (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d t)).property⟩

/-- The physical target of the associated seam is exactly the original
point identified with that outgoing point in the existing quotient. -/
theorem actualOutgoingSeamOfOverlap_physical (p : outgoingComplementOpen x d)
    (q : originalComplementOpen x d S.completion)
    (h : outgoingComplementInclusion x d S.completion p =
      originalComplementInclusion x d S.completion q) :
    actualOutgoingSeamOriginalPoint x d n S (actualOutgoingSeamOfOverlap x d n S p q h) =
      originalComplementToOriginal x d S.completion q := by
  obtain ⟨t,ht,hq⟩ := actualOutgoingOverlap_parameter x d n S p q h
  have hc : actualOutgoingSeamInteriorPoint x d (actualOutgoingSeamOfOverlap x d n S p q h) =
      capInteriorCollarDiffeomorph x d (capAttachmentParameter x d t) := by
    apply Subtype.ext
    exact (congrArg Subtype.val ht).symm
  apply Subtype.ext
  rw [actualOutgoingSeamOriginalPoint_readback]
  change ((capOriginalCollarDiffeomorph x d S.completion
    (actualOutgoingSeamInteriorPoint x d (actualOutgoingSeamOfOverlap x d n S p q h))).val).val = q.val.val
  rw [hc,capOriginalCollar_at_parameter]
  exact congrArg Subtype.val hq
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapSeamGeometry
