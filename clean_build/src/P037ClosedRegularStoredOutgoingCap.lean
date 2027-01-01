import P037OutgoingNativeCapArrow
import P037PairedCoefficientPhysical

/-! The actual normalized cap center and its unchanged native physical lift.
Prove this at a free original cap before inserting the whole band witness. -/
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
open P037PairedNative P026FullOriginalRead P026Ordinary P037OutgoingOriginalCap P037NativeCapArrows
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

theorem outgoing_center_native_cap (center : actual962FullPiece x d n) :
    center.val = P026GG28CapGlobalOutgoing.physicalLift x d n S hn center
      (normalizedCenter x d n hn S center) := by
  have hp := outgoingParameter_point x d n hn S center (normalizedCenter x d n hn S center)
    (normalizedCenter_mem x d n hn S center)
  have hc := normalizedPoint_at_center x d n hn S center
  have hsame := congrArg Subtype.val (hp.trans hc)
  have hphysical := outgoingParameter_physical x d n hn S center
    (normalizedCenter x d n hn S center) (normalizedCenter_mem x d n hn S center)
  exact hsame.symm.trans hphysical

#print axioms outgoing_center_native_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedRegularStored
