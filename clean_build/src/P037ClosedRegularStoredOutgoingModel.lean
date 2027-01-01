import P037PairedCoefficientPhysical


/-! The actual original outgoing cap model reads the original physical
frame. The cap incidence identifies its actual regular seam; the physical
fibre equality follows from the accepted original GG24 frame readback. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedRegularStored
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG02 Geometry.GG24 Geometry.GG26CanonicalFibre Window812 P012Original
open Geometry.GG25Canonical
open Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809 P026MixedOutgoingRegular
open P037PairedNative P026FullOriginalRead P026Ordinary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingRadialProjection001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
  (anchor : Circle) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


variable [NeZero n]

local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem outgoing_model_read (center : actual962FullPiece x d n) (y : E4)
    (b : regularInterior x d n)
    (hcap : b.val.val.2 = P026GG28CapGlobalOutgoing.physicalLift x d n S hn center y)
    (v : AdjointModel) :
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR (.inl center) y
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val v =
      regularFrame x d n S hS hAb anchor b (initialFrame S hS hAb anchor v) := by
  have hf := P026OutgoingCommonFrame.frame_read x d n S hS hAb anchor hn center y b hcap
  change actualOriginalFrame S.bundle (actualGG24FromRegularSeam x d n S.completion b).val.2.val
    ((P026OutgoingCommonFrame.frame x d n S hS hAb anchor hn center y).symm v) = _
  rw [hf,LinearIsometryEquiv.symm_symm]
  exact P026OutgoingGlobal.physical_read x d S hS hAb anchor
    (actualGG24FromRegularSeam x d n S.completion b) v

#print axioms outgoing_model_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedRegularStored
