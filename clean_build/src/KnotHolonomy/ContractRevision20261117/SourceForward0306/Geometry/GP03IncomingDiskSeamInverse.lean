import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03IncomingRetainedSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame
theorem incomingTubeAxisInv (c : Circle) :
    (tubularDiffeomorph unknotRepresentative).symm (unknotRepresentative c) = (c,0) := by
  let L := unknotRepresentative
  have hs : (c,(0 : EuclideanSpace ℝ (Fin 2))) ∈ (tubularHomeomorph L).source := by
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < tubeRadius L
    simpa only [norm_zero] using tubeRadius_pos L
  have h := (tubularHomeomorph L).left_inv hs
  rw [tubularHomeomorph_apply,tubeMap_zero] at h
  exact h
local notation "I2" => 𝓡 2
def incomingDiskBand : TopologicalSpace.Opens physicalIncomingDisk :=
  ⟨incomingDiskToBall ⁻¹' (actualIncomingCapBand x d : Set _),
    (actualIncomingCapBand x d).isOpen.preimage incomingDiskToBall_smooth.continuous⟩
def incomingDiskBandLift (z : incomingDiskBand x d) : actualIncomingCapBand x d :=
  ⟨incomingDiskToBall z.val,z.property⟩
def incomingDiskBandParam (z : incomingDiskBand x d) : UnitS3 × capAttachmentTimeOpen x d :=
  incomingCapBandInverse x d (incomingDiskBandLift x d z)
theorem incomingDiskBandParam_smooth :
    ContMDiff I2 Completion.ambientEndModel ∞ (incomingDiskBandParam x d) := by
  apply (incomingCapBandInverse_smooth x d).comp
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact incomingDiskToBall_smooth.comp contMDiff_subtype_val
theorem incomingDiskBand_axis (z : incomingDiskBand x d) :
    (incomingDiskBandParam x d z).1 ∈ range unknotRepresentative := by
  obtain ⟨q,hq⟩ := z.property
  have he := incomingCapBandInverse_readback x d (incomingDiskBandLift x d z) q hq
  change (incomingCapBandInverse x d _).1 ∈ _
  rw [he]
  exact (incomingCapPoint_divisor_iff _ (capAttachmentWidth_pos x d) q).mp
    (show incomingAttachmentCapPoint x d q ∈ incomingCapDivisor from hq ▸ (incomingPlaneDiskHomeomorph z.val).property)
def incomingDiskParamInverse (z : incomingDiskBand x d) : IncomingSurfaceParam x d :=
  let a := incomingDiskBandParam x d z
  (((tubularDiffeomorph unknotRepresentative).symm a.1).1,a.2)
theorem incomingDiskParamInverse_smooth :
    ContMDiff I2 Completion.surfaceEndModel ∞ (incomingDiskParamInverse x d) := by
  have h := incomingDiskBandParam_smooth x d
  apply ContMDiff.prodMk _ h.snd
  intro z
  have ht := knotImage_subset_tubeImage unknotRepresentative (incomingDiskBand_axis x d z)
  have ha := ((tubularHomeomorph_contMDiffOn_symm unknotRepresentative _ ht).contMDiffAt
    ((tubularHomeomorph unknotRepresentative).open_target.mem_nhds ht)).comp z (h.fst z)
  exact contMDiffAt_fst.comp z ha
theorem incomingDiskSeam_band (u : IncomingSurfaceParam x d) :
    incomingDiskSeamPt x d u ∈ incomingDiskBand x d :=
  ⟨incomingKnotParam x d u,(incomingDiskSeam_raw x d u).symm⟩
theorem incomingDiskParamInverse_left (u : IncomingSurfaceParam x d) :
    incomingDiskParamInverse x d ⟨incomingDiskSeamPt x d u,incomingDiskSeam_band x d u⟩ = u := by
  let z : incomingDiskBand x d := ⟨_,incomingDiskSeam_band x d u⟩
  have e : incomingDiskBandParam x d z = incomingKnotParam x d u :=
    incomingCapBandInverse_readback _ _ _ _ (incomingDiskSeam_raw x d u).symm
  change (((tubularDiffeomorph unknotRepresentative).symm (incomingDiskBandParam x d z).1).1, (incomingDiskBandParam x d z).2) = u
  rw [e]
  change (((tubularDiffeomorph unknotRepresentative).symm (unknotRepresentative u.1)).1,u.2) = u
  rw [incomingTubeAxisInv]
#print axioms incomingDiskParamInverse_smooth
#print axioms incomingDiskParamInverse_left
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
