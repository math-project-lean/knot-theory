import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03IncomingSeamDiffeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualSigmaIncomingChain
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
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


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

local notation "T" => capAttachmentTimeOpen x d
/-- The actual incoming SOURCE overlap is the original angular-time
collar, with inverse the native incoming disk band clock. -/
def actual_CT01_incoming_source_collar : IncomingSurfaceParam x d ≃ₜ incomingDiskBand x d := by
  let f : IncomingSurfaceParam x d → incomingDiskBand x d :=
    fun u => ⟨incomingDiskSeamPt x d u,incomingDiskSeam_band x d u⟩
  let g := incomingDiskParamInverse x d
  have l : Function.LeftInverse g f := incomingDiskParamInverse_left x d
  have r : Function.RightInverse g f := by
    intro z
    obtain ⟨p,hp⟩ := (disk_band_iff x d G z.val).mp z.property
    obtain ⟨u,hu,_⟩ := (incoming_seam_full_graph x d G z.val p).mp hp.symm
    have h : z = f u := Subtype.ext hu
    rw [h,l u]
  refine ⟨⟨f,g,l,r⟩,?_,(incomingDiskParamInverse_smooth x d).continuous⟩
  apply Continuous.subtype_mk
  apply incomingPlaneDiskHomeomorph.isEmbedding.isInducing.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous (fun u : IncomingSurfaceParam x d => incomingDiskToBall (incomingDiskSeamPt x d u))
  simp_rw [incomingDiskSeam_raw]
  exact (incomingAttachmentCapPoint_isOpenEmbedding x d).continuous.comp
    ((unknotRepresentative.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd)

theorem actual_CT01_incoming_source_collar_read (u : IncomingSurfaceParam x d) :
    ((actual_CT01_incoming_source_collar x d G) u).val = incomingDiskSeamPt x d u := rfl
#print axioms actual_CT01_incoming_source_collar_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
