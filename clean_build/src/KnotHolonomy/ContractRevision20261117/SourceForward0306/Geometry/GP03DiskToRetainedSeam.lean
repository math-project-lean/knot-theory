import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03IncomingDiskSeamInverse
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
open KnotHolonomy.Family.KnotTubularNeighborhood
theorem incomingDiskParamInverse_right (z : incomingDiskBand x d) :
    incomingDiskSeamPt x d (incomingDiskParamInverse x d z) = z.val := by
  obtain ⟨t,ht⟩ := z.property
  have he : incomingDiskBandParam x d z = t := incomingCapBandInverse_readback x d _ t ht
  obtain ⟨c,hc⟩ := incomingDiskBand_axis x d z
  have hct : unknotRepresentative c = t.1 := hc.trans (congrArg Prod.fst he)
  have hu : incomingDiskParamInverse x d z = (c,t.2) := by
    unfold incomingDiskParamInverse
    rw [he]; dsimp only; rw [← hct,incomingTubeAxisInv]
  apply incomingPlaneDiskHomeomorph.injective
  apply Subtype.ext
  change incomingDiskToBall (incomingDiskSeamPt x d _) = incomingDiskToBall z.val
  rw [incomingDiskSeam_raw,hu,show incomingKnotParam x d (c,t.2) = t from Prod.ext hct rfl]
  exact ht
def diskToRetainedActual (z : incomingDiskBand x d) : originalSurfacePortion x d G :=
  incomingOriginalSurfaceSeamPt x d G (incomingDiskParamInverse x d z)
theorem diskToRetainedActual_smooth :
    letI := G.surfaceCharts
    ContMDiff (𝓡 2) (𝓡 2) ∞ (diskToRetainedActual x d G) := by
  letI := G.surfaceCharts
  exact (incomingRetainedSeam_smooth x d G).comp (incomingDiskParamInverse_smooth x d)
theorem diskToRetainedActual_exact (z : incomingDiskBand x d) :
    incomingDiskInDivisor x d G z.val = retainedInDivisor x d G (diskToRetainedActual x d G z) := by
  exact (incoming_seam_full_graph x d G _ _).mpr
    ⟨incomingDiskParamInverse x d z,(incomingDiskParamInverse_right x d z).symm,rfl⟩
#print axioms incomingDiskParamInverse_right
#print axioms diskToRetainedActual_smooth
#print axioms diskToRetainedActual_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
