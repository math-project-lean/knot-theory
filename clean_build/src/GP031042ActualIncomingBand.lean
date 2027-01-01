import GP031042ActualRadialSliceV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualCapInteriorCollar Completion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualIncomingCapBand : TopologicalSpace.Opens incomingCapBall :=
  ⟨range (incomingAttachmentCapPoint x d),(incomingAttachmentCapPoint_isOpenEmbedding x d).isOpen_range⟩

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
  (GP031042RadialV2.incomingOrdinaryRadialDiffeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm
    (incomingCapAnnulusLift x d q)

theorem incomingCapBandInverse_readback (q : actualIncomingCapBand x d)
    (p : UnitS3 × capAttachmentTimeOpen x d) (hp : incomingAttachmentCapPoint x d p = q.val) :
    incomingCapBandInverse x d q = p := by
  let H := GP031042RadialV2.incomingOrdinaryRadialDiffeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)
  have he : incomingCapAnnulusLift x d q = H p := Subtype.ext (congrArg (fun u : incomingCapBall => u.val) hp.symm)
  change H.symm (incomingCapAnnulusLift x d q) = p
  rw [he,Diffeomorph.symm_apply_apply]

theorem incomingCapBandInverse_smooth :
    ContMDiff 𝓘(ℝ,E4) ambientEndModel ∞ (incomingCapBandInverse x d) :=
  (GP031042RadialV2.incomingOrdinaryRadialDiffeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm.contMDiff.comp
    (incomingCapAnnulusLift_smooth x d)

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


#print axioms actualIncomingCapBand
#print axioms incomingCapAnnulusLift
#print axioms incomingCapAnnulusLift_smooth
#print axioms incomingCapBandInverse
#print axioms incomingCapBandInverse_readback
#print axioms incomingCapBandInverse_smooth
#print axioms actualIncomingCapBandDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
