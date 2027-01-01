import P037OriginalBandSourcePoints
import P037ExactBandOutgoingReadout

/-! The exact outgoing original physical SOURCE fibre is read through the
accepted original GG24 frame on the same GG25 regular seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG01 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG41Original P037BandPoints P037BandFrames P037OriginalFlat P037SameWitness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]

def outgoingRegularBandSeam (y : outgoingRegularBoundaryOpen x d n) (s : BandOffset w.B.gamma) :
    regularInterior x d n := by
  refine ⟨outgoingOriginalSeam x d n hn S anchor w.B (y.val,s),?_⟩
  change (outgoingFullProductMap x d n (y.val,bandAttachmentTime x d n hn S anchor w.B s)).val.1.1
    ∉range d.representative
  rw [outgoingFullProductMap_parameter]
  exact y.property

theorem outgoingRegularBandSourcePoint_eq (y : outgoingRegularBoundaryOpen x d n) (s : BandOffset w.B.gamma) :
    (actualGG24FromRegularSeam x d n S.completion (outgoingRegularBandSeam x d n S hn anchor w y s)).val.2.val =
      outgoingSourcePoint x d n S (outgoingRegularBandParameter x d n S hn anchor w y s) := by
  apply Subtype.ext
  rw [actualGG24FromRegularSeam_physical]
  change originalCollarAmbient x d S.completion true
      (outgoingFullProductMap x d n (y.val,bandAttachmentTime x d n hn S anchor w.B s)).val.1 = _
  rw [outgoingFullProductMap_parameter]
  rfl

variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

def outgoingRegularBandFibre (y : outgoingRegularBoundaryOpen x d n) (s : BandOffset w.B.gamma) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ]
      Fiber S.bundle (outgoingSourcePoint x d n S (outgoingRegularBandParameter x d n S hn anchor w y s)) := by
  let J := actualCanonicalPhysicalFrame x d S hS hAb anchor
    (actualGG24FromRegularSeam x d n S.completion (outgoingRegularBandSeam x d n S hn anchor w y s))
  exact (outgoingRegularBandSourcePoint_eq x d n S hn anchor w y s) ▸ J

#print axioms outgoingRegularBandSeam
#print axioms outgoingRegularBandSourcePoint_eq
#print axioms outgoingRegularBandFibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
