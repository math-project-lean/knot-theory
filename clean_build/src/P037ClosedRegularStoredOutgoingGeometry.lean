import P037PairedAllRetainedCapDomain
import P037ClosedRegularStoredOutgoingCap
import P037ClosedRegularStoredOutgoingRegular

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
open P037PairedNative P026FullOriginalRead P026Ordinary P026FullRegularity
open Geometry.GG25Canonical P037OriginalSourceSections
open P012Original P037OutgoingOriginalCap P037NativeCapArrows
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
  (w : P037SameWitness.Paired x d n S hn anchor) [NeZero n]



local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" p => outgoingCenter x d n hn S anchor w.B p
local notation "Y" p => normalizedCenter x d n hn S (C p)
local notation "Z" p => outgoingOriginalSeam x d n hn S anchor w.B p
local notation "L" p => outgoing_band_sourceLift x d n S hn anchor w p

theorem outgoing_band_native_cap (p : OutgoingBoundary x d n × BandOffset w.B.gamma) :
    (Z p).val.2 = P026GG28CapGlobalOutgoing.physicalLift x d n S hn (C p) (Y p) := by
  exact outgoing_center_native_cap x d n S hn (C p)

theorem outgoing_band_regular (p : OutgoingBoundary x d n × BandOffset w.B.gamma)
    (hr : Regular x d n S hn w.Q.D7.charts.beta (.inl (C p)) (Y p)) :
    (Z p).val.1.1 ∉ range d.representative := by
  exact outgoing_regular_of_arrow x d n S hn w.Q.D7.charts.beta
    (C p) (Y p) (Z p) (outgoing_band_native_cap x d n S hn anchor w p)
    (L p).arrow (L p).sourceIndex.property (L p).mem hr

def outgoing_band_seam (p : OutgoingBoundary x d n × BandOffset w.B.gamma)
    (hr : Regular x d n S hn w.Q.D7.charts.beta (.inl (C p)) (Y p)) :
    regularInterior x d n := ⟨Z p,outgoing_band_regular x d n S hn anchor w p hr⟩

theorem outgoing_band_original_lift (p : OutgoingBoundary x d n × BandOffset w.B.gamma)
    (b : regularInterior x d n) (hb : b.val=Z p) :
    OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl (C p))).projection (Y p))
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val := by
  refine ⟨outgoingRetainedPoint x d n hn S anchor w.B p,?_,?_⟩
  · have hbase := congrArg (fun z : ActualOutgoingFilledSeam x d n => z.val.1) hb
    have hparameter := hbase.trans (outgoingFullProductHomeomorph_parameter x d n hn
      (p.1,bandAttachmentTime x d n hn S anchor w.B p.2))
    exact (congrArg (originalCollarAmbient x d S.completion true) hparameter).symm
  · exact (outgoing_center_projection x d n hn S anchor w.B w.Q.D7.charts.beta p).symm

#print axioms outgoing_band_native_cap
#print axioms outgoing_band_regular
#print axioms outgoing_band_seam
#print axioms outgoing_band_original_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedRegularStored
