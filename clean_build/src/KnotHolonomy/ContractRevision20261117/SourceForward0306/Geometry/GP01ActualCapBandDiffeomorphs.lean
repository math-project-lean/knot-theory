import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAttachmentParameterSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualCapInteriorCollar Completion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualOutgoingCapBand : TopologicalSpace.Opens (capAttachmentBall x d) :=
  ⟨range (capAttachmentCapPoint x d),(capAttachmentCapPoint_isOpenEmbedding x d).isOpen_range⟩

def actualIncomingCapBand : TopologicalSpace.Opens incomingCapBall :=
  ⟨range (incomingAttachmentCapPoint x d),(incomingAttachmentCapPoint_isOpenEmbedding x d).isOpen_range⟩

def outgoingCapInteriorLift (q : actualOutgoingCapBand x d) : capInteriorCollarOpen x d :=
  ⟨q.val.val,by
    obtain ⟨p,hp⟩ := q.property
    rw [←hp]
    exact (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p)).property⟩

theorem outgoingCapInteriorLift_smooth :
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (outgoingCapInteriorLift x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentBall x d)).comp
    (contMDiff_subtype_val (U := actualOutgoingCapBand x d))

theorem outgoingCapInterior_inverse_readback (q : actualOutgoingCapBand x d)
    (p : UnitS3 × capAttachmentTimeOpen x d) (hp : capAttachmentCapPoint x d p = q.val) :
    (capInteriorCollarDiffeomorph x d).symm (outgoingCapInteriorLift x d q) = capAttachmentParameter x d p := by
  have he : outgoingCapInteriorLift x d q = capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p) :=
    Subtype.ext (congrArg (fun u : capAttachmentBall x d => u.val) hp.symm)
  rw [he,Diffeomorph.symm_apply_apply]

def outgoingCapBandInverse (q : actualOutgoingCapBand x d) : UnitS3 × capAttachmentTimeOpen x d :=
  let p := (capInteriorCollarDiffeomorph x d).symm (outgoingCapInteriorLift x d q)
  (p.val.1,⟨p.val.2,by
    obtain ⟨u,hu⟩ := q.property
    change ((capInteriorCollarDiffeomorph x d).symm (outgoingCapInteriorLift x d q)).val.2 ∈ _
    rw [outgoingCapInterior_inverse_readback x d q u hu]
    exact u.2.property⟩)

theorem outgoingCapBandInverse_readback (q : actualOutgoingCapBand x d)
    (p : UnitS3 × capAttachmentTimeOpen x d) (hp : capAttachmentCapPoint x d p = q.val) :
    outgoingCapBandInverse x d q = p := by
  apply Prod.ext
  · exact congrArg (fun u : capInteriorParameterOpen x d => u.val.1)
      (outgoingCapInterior_inverse_readback x d q p hp)
  · apply Subtype.ext
    exact congrArg (fun u : capInteriorParameterOpen x d => u.val.2)
      (outgoingCapInterior_inverse_readback x d q p hp)

theorem outgoingCapBandInverse_smooth :
    ContMDiff 𝓘(ℝ,E4) ambientEndModel ∞ (outgoingCapBandInverse x d) := by
  have hp := (contMDiff_subtype_val (U := capInteriorParameterOpen x d)).comp
    ((capInteriorCollarDiffeomorph x d).symm.contMDiff.comp (outgoingCapInteriorLift_smooth x d))
  have ht : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ (fun q => (outgoingCapBandInverse x d q).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    exact hp.snd
  exact hp.fst.prodMk ht

def incomingCapAnnulusLift (q : actualIncomingCapBand x d) : incomingAnnulus :=
  ⟨q.val.val,by
    obtain ⟨p,hp⟩ := q.property
    rw [←hp]
    exact (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p).property⟩

theorem incomingCapAnnulusLift_smooth :
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (incomingCapAnnulusLift x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingAnnulus _).mp
  exact (contMDiff_subtype_val (U := incomingCapBall)).comp
    (contMDiff_subtype_val (U := actualIncomingCapBand x d))

def incomingCapBandInverse (q : actualIncomingCapBand x d) : UnitS3 × capAttachmentTimeOpen x d :=
  (incomingOrdinaryRadialDiffeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
    (incomingCapAnnulusLift x d q)

theorem incomingCapBandInverse_readback (q : actualIncomingCapBand x d)
    (p : UnitS3 × capAttachmentTimeOpen x d) (hp : incomingAttachmentCapPoint x d p = q.val) :
    incomingCapBandInverse x d q = p := by
  let H := incomingOrdinaryRadialDiffeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)
  have he : incomingCapAnnulusLift x d q = H p := Subtype.ext (congrArg (fun u : incomingCapBall => u.val) hp.symm)
  change H.symm (incomingCapAnnulusLift x d q) = p
  rw [he,Diffeomorph.symm_apply_apply]

theorem incomingCapBandInverse_smooth :
    ContMDiff 𝓘(ℝ,E4) ambientEndModel ∞ (incomingCapBandInverse x d) :=
  (incomingOrdinaryRadialDiffeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm.contMDiff.comp
    (incomingCapAnnulusLift_smooth x d)

def actualOutgoingCapBandDiffeomorph :
    Diffeomorph ambientEndModel 𝓘(ℝ,E4)
      (UnitS3 × capAttachmentTimeOpen x d) (actualOutgoingCapBand x d) ∞ where
  toEquiv :=
    { toFun := fun p => ⟨capAttachmentCapPoint x d p,mem_range_self p⟩
      invFun := outgoingCapBandInverse x d
      left_inv := fun p => outgoingCapBandInverse_readback x d _ p rfl
      right_inv := fun q => by
        obtain ⟨p,hp⟩ := q.property
        apply Subtype.ext
        exact (congrArg _ (outgoingCapBandInverse_readback x d q p hp)).trans hp }
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (actualOutgoingCapBand x d) _).mp (actualOutgoingCapPoint_smooth x d)
  contMDiff_invFun := outgoingCapBandInverse_smooth x d

def actualIncomingCapBandDiffeomorph :
    Diffeomorph ambientEndModel 𝓘(ℝ,E4)
      (UnitS3 × capAttachmentTimeOpen x d) (actualIncomingCapBand x d) ∞ where
  toEquiv :=
    { toFun := fun p => ⟨incomingAttachmentCapPoint x d p,mem_range_self p⟩
      invFun := incomingCapBandInverse x d
      left_inv := fun p => incomingCapBandInverse_readback x d _ p rfl
      right_inv := fun q => by
        obtain ⟨p,hp⟩ := q.property
        apply Subtype.ext
        exact (congrArg _ (incomingCapBandInverse_readback x d q p hp)).trans hp }
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (actualIncomingCapBand x d) _).mp (actualIncomingCapPoint_smooth x d)
  contMDiff_invFun := incomingCapBandInverse_smooth x d

#print axioms actualOutgoingCapBandDiffeomorph
#print axioms actualIncomingCapBandDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
