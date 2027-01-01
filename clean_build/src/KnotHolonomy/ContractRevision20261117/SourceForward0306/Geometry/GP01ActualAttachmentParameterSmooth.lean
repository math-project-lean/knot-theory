import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualIncomingRadialSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualCapInteriorCollar SourceActualCollarIdentification SourceActualCapOriginalCollar
open SourceActualCapSphereCoordinates SourceTruncatedCollarGluing Completion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

theorem actualAttachmentParameter_smooth :
    ContMDiff ambientEndModel EndModel ∞ (capAttachmentParameter x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorParameterOpen x d) _).mp
  exact contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)

theorem actualOutgoingCapPoint_smooth :
    ContMDiff ambientEndModel 𝓘(ℝ,E4) ∞ (capAttachmentCapPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentBall x d) _).mp
  exact (contMDiff_subtype_val (U := capInteriorCollarOpen x d)).comp ((capInteriorCollarDiffeomorph x d).contMDiff.comp
    (actualAttachmentParameter_smooth x d))

theorem actualAttachmentShift_smooth :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (capAttachmentShift x d) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
  exact contMDiff_const.add contMDiff_subtype_val

def actualShiftedAttachmentParameter (p : UnitS3 × capAttachmentTimeOpen x d) :
    UnitS3 × Completion.PositiveTime := (p.1,capAttachmentShift x d p.2)

theorem actualShiftedAttachmentParameter_smooth :
    ContMDiff ambientEndModel ambientEndModel ∞ (actualShiftedAttachmentParameter x d) :=
  contMDiff_fst.prodMk ((actualAttachmentShift_smooth x d).comp contMDiff_snd)

theorem actualOutgoingOriginalPoint_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff ambientEndModel (𝓡 4) ∞ (capAttachmentOriginalPoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentOriginalPiece x d G) _).mp
  change ContMDiff ambientEndModel (𝓡 4) ∞
    ((Subtype.val : actualEndOpen G true → Completion.Ambient d.disk) ∘
      (actualEndDiffeomorph G true) ∘ actualShiftedAttachmentParameter x d)
  exact (contMDiff_subtype_val (U := actualEndOpen G true)).comp ((actualEndDiffeomorph G true).contMDiff.comp
    (actualShiftedAttachmentParameter_smooth x d))

theorem actualIncomingOriginalPoint_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff ambientEndModel (𝓡 4) ∞ (incomingAttachmentOriginalPoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentOriginalPiece x d G) _).mp
  change ContMDiff ambientEndModel (𝓡 4) ∞
    ((Subtype.val : actualEndOpen G false → Completion.Ambient d.disk) ∘
      (actualEndDiffeomorph G false) ∘ actualShiftedAttachmentParameter x d)
  exact (contMDiff_subtype_val (U := actualEndOpen G false)).comp ((actualEndDiffeomorph G false).contMDiff.comp
    (actualShiftedAttachmentParameter_smooth x d))

theorem actualIncomingCapPoint_smooth :
    ContMDiff ambientEndModel 𝓘(ℝ,E4) ∞ (incomingAttachmentCapPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
  change ContMDiff ambientEndModel 𝓘(ℝ,E4) ∞
    ((Subtype.val : incomingAnnulus → E4) ∘ incomingCollarHomeomorph
      (capAttachmentWidth x d) (capAttachmentWidth_pos x d))
  exact (contMDiff_subtype_val (U := incomingAnnulus)).comp
    (incomingOrdinary_forward_smooth (capAttachmentWidth x d) (capAttachmentWidth_pos x d))

#print axioms actualIncomingCapPoint_smooth
#print axioms actualOutgoingCapPoint_smooth
#print axioms actualIncomingOriginalPoint_smooth
#print axioms actualOutgoingOriginalPoint_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
