import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PrescribedOriginalSeamSheet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineFullCollarAllDeckPowers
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

open SourceCapFullDiskTransition SourceActualCapPositiveDeck
theorem prescribed_GG24_seam_injective : Injective (actualGG24FromRegularSeam x d n G) := by
  intro u v e
  have pt := congrArg (fun b : ActualOutgoingLiftedEnd x d G n=>b.val.2.val.val) e
  rw [actualGG24FromRegularSeam_physical,actualGG24FromRegularSeam_physical] at pt
  have h : u.val.val.1=v.val.val.1 := (originalCollar_embedding x d G true).injective pt
  have cap := congrArg (fun b : ActualOutgoingLiftedEnd x d G n=>capCoverInclusion x d n (actualBoundaryCoverCap x d n b.val.1)) e
  rw [actualGG24FromRegularSeam_cap,actualGG24FromRegularSeam_cap] at cap
  apply Subtype.ext
  apply (actualFullCollarBijection x d n).symm.injective
  exact Prod.ext (Subtype.ext (Prod.ext cap (congrArg (fun s : UnitS3 × capAttachmentTimeOpen x d=>s.1) h))) (congrArg (fun s : UnitS3 × capAttachmentTimeOpen x d=>s.2) h)
theorem actualGG24FromRegularSeam_fullClock (hn : 0<n) (z : regularInterior x d n) :
    let D : regularInterior x d n := ⟨actualOutgoingFilledDeckHomeomorph x d n hn z.val,z.property⟩
    actualGG24FromRegularSeam x d n G D=actualOutgoingPositiveDeck x d G n (actualGG24FromRegularSeam x d n G z) := by
  let D : regularInterior x d n := ⟨actualOutgoingFilledDeckHomeomorph x d n hn z.val,z.property⟩
  have b := actualFullCollar_inverse_clock_powers x d n hn 1 z.val
  have caps := congrArg (fun q : boundaryCylinder x d n=>q.1.val.1) b
  change (originalFullCollarBackward x d n D.val).1.val.1=capFilledPositiveDeck x d n (originalFullCollarBackward x d n z.val).1.val.1 at caps
  rw [←actualGG24FromRegularSeam_cap x d n G D,←actualGG24FromRegularSeam_cap x d n G z] at caps
  apply Subtype.ext; apply Prod.ext
  · apply Subtype.ext; apply Prod.ext
    · apply capCoverInclusion_injective x d n; exact caps
    · rfl
  · rfl
#print axioms prescribed_GG24_seam_injective
#print axioms actualGG24FromRegularSeam_fullClock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
