import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingFilledSeam
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def IncomingNativeFilledSeam (n : ℕ) :=
  {z : (UnitS3 × capAttachmentTimeOpen x d) × E2 // coverMap n z.2 =
      unknotNormalReadout (incomingAttachmentCapPoint x d z.1).val}

theorem incomingNativeSeam_radius (n : ℕ) (z : IncomingNativeFilledSeam x d n) :
    ‖z.val.2‖ = ‖unknotNormalReadout (incomingAttachmentCapPoint x d z.val.1).val‖ :=
  (coverMap_norm n z.val.2).symm.trans (congrArg norm z.property)

theorem incomingNativeSeam_original_axis (n : ℕ) (z : IncomingNativeFilledSeam x d n) :
    z.val.2 = 0 ↔ (incomingAttachmentOriginalPoint x d G z.val.1).val ∈
      range (Completion.surfaceMap d.disk) := by
  rw [←actualIncomingAttachment_divisor_iff]
  change z.val.2 = 0 ↔ _ ∧ _
  rw [←unknotNormalReadout_eq_zero_iff]
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [←incomingNativeSeam_radius x d n z,h,norm_zero]
  · intro h
    apply norm_eq_zero.mp
    rw [incomingNativeSeam_radius x d n z,h,norm_zero]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeam_radius
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeam_original_axis
