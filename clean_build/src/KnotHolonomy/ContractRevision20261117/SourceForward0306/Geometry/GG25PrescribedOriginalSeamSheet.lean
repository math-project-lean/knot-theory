import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalFilledCollarHomeomorphism
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Family.KnotComplement GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open GG20 GG24
universe u
variable (G : Completion.Geometry d.disk)
def boundarySheetAfterCollar (v : regularInterior x d n) : ActualBoundaryCover x d n :=
  let b := interiorToBoundary x d n (interiorRegPoint x d n v)
  ⟨(b.val.1,b.val.2.1),b.property⟩
theorem boundarySheetAfterCollar_cont : Continuous (boundarySheetAfterCollar x d n) := by
  have c := (interiorToBoundary_continuous x d n).comp (interiorReg_cont x d n)
  exact (((continuous_fst.comp continuous_subtype_val).comp c).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp c)).subtype_mk _
def actualGG24FromRegularSeam (v : regularInterior x d n) : ActualOutgoingLiftedEnd x d G n :=
  actualOutgoingTimeLift x d G n (boundarySheetAfterCollar x d n v,capAttachmentShift x d v.val.val.1.2)
theorem actualGG24FromRegularSeam_cont : Continuous (actualGG24FromRegularSeam x d n G) := by
  exact (actualOutgoingTimeLiftHomeomorph x d G n).continuous.comp ((boundarySheetAfterCollar_cont x d n).prodMk
    ((capAttachmentShift_isOpenEmbedding x d).continuous.comp (continuous_snd.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))))
theorem actualGG24FromRegularSeam_physical (v : regularInterior x d n) :
    (actualGG24FromRegularSeam x d n G v).val.2.val.val=(actualOutgoingFilledOriginal x d G n v.val).val := rfl
theorem actualGG24FromRegularSeam_cap (v : regularInterior x d n) :
    capCoverInclusion x d n (actualBoundaryCoverCap x d n (actualGG24FromRegularSeam x d n G v).val.1)=
      (originalFullCollarBackward x d n v.val).1.val.1 := (actualBackward_regular_cap x d n v).symm
#print axioms actualGG24FromRegularSeam_cont
#print axioms actualGG24FromRegularSeam_physical
#print axioms actualGG24FromRegularSeam_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
