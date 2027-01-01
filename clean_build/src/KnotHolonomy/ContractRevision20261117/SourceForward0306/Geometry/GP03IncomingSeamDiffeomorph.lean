import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03DiskToRetainedSeam
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03RetainedToIncomingDisk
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
theorem incomingRetainedSeam_band (u : IncomingSurfaceParam x d) :
    incomingOriginalSurfaceSeamPt x d G u ∈ retainedIncomingBand x d G :=
  ⟨incomingKnotParam x d u,(incomingRetainedSeam_raw x d G u).symm⟩
theorem disk_band_iff (z : physicalIncomingDisk) :
    z ∈ incomingDiskBand x d ↔ incomingDiskInDivisor x d G z ∈ range (retainedInDivisor x d G) := by
  constructor
  · intro hz
    exact ⟨_,(diskToRetainedActual_exact x d G ⟨z,hz⟩).symm⟩
  · rintro ⟨p,hp⟩
    obtain ⟨u,rfl,_⟩ := (incoming_seam_full_graph x d G z p).mp hp.symm
    exact incomingDiskSeam_band x d u
theorem retained_band_iff (P : GP01Data x d G) (p : originalSurfacePortion x d G) :
    p ∈ retainedIncomingBand x d G ↔ retainedInDivisor x d G p ∈ range (incomingDiskInDivisor x d G) := by
  constructor
  · intro hp
    exact ⟨_,retainedSeamToDisk_exact x d G P ⟨p,hp⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,_,rfl⟩ := (incoming_seam_full_graph x d G z p).mp hz
    exact incomingRetainedSeam_band x d G u
def incomingSeamDiffeomorph (P : GP01Data x d G) :
    letI := G.surfaceCharts
    Diffeomorph (𝓡 2) (𝓡 2) (incomingDiskBand x d) (retainedIncomingBand x d G) ∞ := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let f : incomingDiskBand x d → retainedIncomingBand x d G := fun z =>
    ⟨diskToRetainedActual x d G z, incomingRetainedSeam_band x d G (incomingDiskParamInverse x d z)⟩
  let g : retainedIncomingBand x d G → incomingDiskBand x d := fun p =>
    ⟨retainedSeamToDisk x d G P p, (disk_band_iff x d G _).mpr ⟨p.val,(retainedSeamToDisk_exact x d G P p).symm⟩⟩
  exact { toFun := f, invFun := g
          left_inv := fun z => Subtype.ext ((incomingDiskInDivisor_isOpenEmbedding x d G).injective
            ((retainedSeamToDisk_exact x d G P (f z)).trans (diskToRetainedActual_exact x d G z).symm))
          right_inv := fun p => Subtype.ext ((retainedInDivisor_open x d G).injective
            ((diskToRetainedActual_exact x d G (g p)).symm.trans (retainedSeamToDisk_exact x d G P p)))
          contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (diskToRetainedActual_smooth x d G)
          contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (retainedSeamToDisk_smooth x d G P) }
theorem incomingSeamDiffeomorph_point (P : GP01Data x d G) (z : incomingDiskBand x d) :
    incomingDiskInDivisor x d G z.val = retainedInDivisor x d G (incomingSeamDiffeomorph x d G P z).val :=
  diskToRetainedActual_exact x d G z
#print axioms incomingSeamDiffeomorph
#print axioms incomingSeamDiffeomorph_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
