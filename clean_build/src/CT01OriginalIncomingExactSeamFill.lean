import CT01OriginalPhysicalIncomingIntegralFill
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function Manifold
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIncomingExactSeamFill
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OriginalPhysicalIncomingIntegralFill CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "R" => originalSurfacePortion x d G

def originalIncomingAngleSeam (t : T) : C(Circle,physicalIncomingDisk) := by
  have c : Continuous (fun u : IncomingSurfaceParam x d => incomingDiskSeamPt x d u) := by
    apply incomingPlaneDiskHomeomorph.isEmbedding.isInducing.continuous_iff.mpr
    apply Continuous.subtype_mk
    change Continuous (fun u : IncomingSurfaceParam x d => incomingDiskToBall (incomingDiskSeamPt x d u))
    simp_rw [incomingDiskSeam_raw]
    exact (incomingAttachmentCapPoint_isOpenEmbedding x d).continuous.comp
      ((unknotRepresentative.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd)
  exact ⟨fun θ => incomingDiskSeamPt x d (θ,t),c.comp (continuous_id.prodMk continuous_const)⟩

/-- This literal posted incoming angular map is the exact historical
incoming clock endpoint, not an arbitrary circle in the physical disk. -/
theorem original_incoming_exact_seam_posts
    (t : T) (θ : Circle) (r : R)
    (hr : r.val = surfaceEnd d.disk (innerSourceBoundary d.disk θ,
      positiveTimeToEndTime (capAttachmentShift x d t))) :
    retainedMap x d G r = incomingMap x d G (originalIncomingAngleSeam x d t θ) := by
  have h : r = incomingOriginalSurfaceSeamPt x d G (θ,t) := Subtype.ext hr
  rw [h]
  exact (incoming_exact_seam x d G (θ,t)).symm

theorem original_incoming_exact_angular_fill
    (t : T) (a : (chains Circle).X 1) (ha : (chains Circle).d 1 0 a = 0) :
    ∃ i : (chains physicalIncomingDisk).X 2,
      (chains physicalIncomingDisk).d 2 1 i = - (push (originalIncomingAngleSeam x d t)).f 1 a :=
  original_incoming_negative_seam_integral_fill _ a ha

#print axioms original_incoming_exact_seam_posts
#print axioms original_incoming_exact_angular_fill
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIncomingExactSeamFill
