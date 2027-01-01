import P037PairedAllRetainedCapDomain
import P037ClosedRegularStoredOutgoingModel

/-! The actual outgoing regular seam is obtained from original SOURCE
incidence. The native cap and original base remain the same canonical band
point. No compatible frame or coefficient equation is assumed. -/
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
open Geometry.GG01 Geometry.GG02 Geometry.GG41 Geometry.GG41Original Geometry.GG26CanonicalFibre Window812
open Geometry.GG02.Outgoing809 Geometry.GG02.Reentry1008
open Geometry.GG02.NormalizedFamily809 P037BandPoints P037FullOriginalBand P037FullOriginalCapCenters
open P037PairedNative P026FullOriginalRead P026Ordinary P026FullRegularity P026FullBundle
open Geometry.GG25Canonical P037OriginalSourceSections
open P012Original P037OutgoingOriginalCap
open Geometry.GG02.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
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
  [NeZero n]



local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
/-! Derive regularity before inserting the canonical band chooser. The
original arrow, original regularity predicate and exact native cap remain
explicit inputs; no desired frame or coefficient conclusion is assumed. -/
theorem outgoing_regular_of_arrow (β : ℝ) (center : actual962FullPiece x d n)
    (y : E4) (z : ActualOutgoingFilledSeam x d n)
    (hcap : z.val.2 = P026GG28CapGlobalOutgoing.physicalLift x d n S hn center y)
    {j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β (.inl center) j)
    (hj : Noncap x d n S j) (hy : y ∈ A.base.source)
    (hr : Regular x d n S hn β (.inl center) y) :
    z.val.1.1 ∉ range d.representative := by
  obtain ⟨q,hq⟩ := lift_of_noncap_target x d n S A hj y hy hr
  obtain ⟨b,hb,_⟩ := P026OutgoingCommonFrame.original_lift_regular_seam x d n S hn
    center y (A.source hy) q hq
  have he : b.val = z := outgoing779_original_cap_component_injective x d n
    (hb.trans hcap.symm)
  exact (congrArg (fun z : ActualOutgoingFilledSeam x d n =>
    z.val.1.1 ∉ range d.representative) he).mp b.property

#print axioms outgoing_regular_of_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedRegularStored
