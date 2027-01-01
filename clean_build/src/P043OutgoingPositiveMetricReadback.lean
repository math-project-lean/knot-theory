import P043RotationIncomingTensor
import P043IncomingPhysicalChannel
import P043AlternatingTwoProjection
import P043RotationHodgePostcompose
import P043RotationIncomingSourceMetric
import P043RotationOutgoingCapSource
import P043RotationNativeAlternation
import P043RotationOutgoingPhysicalSource
import P037OutgoingPairedMetric
import P043N04CapTargetPrefixAssembly
import P043N04CapTargetSourcePrefixAssembly
set_option maxErrors 1

/-! N04 physical cap-target assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/


/-! Preserved helper module: P043RotationOutgoingPhysicalTargetSource. -/

/-! Preserved helper module: P043RotationOutgoingPositiveParameter. -/
section P043N04CapTargetAssemblyPart6


/-! The genuine normalized outgoing cap parameter in its own positive
native chart. The full metric and orientation equalities include axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPositiveParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OutgoingOriginalCap P037OrientedCharts P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (hn : 0<n) (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "rawC" => P037OutgoingCalibration.actualCharts x d n hn S anchor w.B hS
local notation "A" => P037OutgoingCalibration.calibration x d n hn S anchor w.B hS
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS

def coordinates (q : actual962FullPiece x d n) (b : Bool) : E4≃L[ℝ]E4 :=
  (toRawCoordinates x d n hn S q).trans (signEquiv b)

theorem sign_exists (q : actual962FullPiece x d n) (z : E4) :
    ∃b : Bool,P037OutgoingCalibration.capSign x d n (capIndex x d n q)
      (toRawCoordinates x d n hn S q z)=signValue b := by
  rcases sq_eq_one_iff.mp
    (P037OutgoingCalibration.capSign_square x d n (capIndex x d n q)
      (toRawCoordinates x d n hn S q z)) with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem raw_value (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain) :
    letI := CS
    rawC (.inl (capIndex x d n q)) (param q z)=toRawCoordinates x d n hn S q z := by
  letI := CS
  exact (rawC (.inl (capIndex x d n q))).right_inv
    (normalized_mem_cap_target x d n hn S q z hz)

theorem chart_source (q : actual962FullPiece x d n) (b : Bool) (z : E4)
    (hz : z∈(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain)
    (hb : P037OutgoingCalibration.capSign x d n (capIndex x d n q)
      (toRawCoordinates x d n hn S q z)=signValue b) :
    letI := CS
    param q z∈(C (.inl (capIndex x d n q),b)).source := by
  letI := CS
  change param q z∈(refinedChart (𝓡 4) rawC (A).sign (A).locally_constant
    (.inl (capIndex x d n q),b)).source
  apply (congrArg
    (fun T : Set (ActualOutgoingAuxiliaryNativeCap x d n hn) => param q z ∈ T)
    (P037OrientedCharts.refinedChart_source (𝓡 4) rawC (A).sign (A).locally_constant
      (.inl (capIndex x d n q),b))).mpr
  have hp : param q z∈(rawC (.inl (capIndex x d n q))).source :=
    (rawC (.inl (capIndex x d n q))).map_target
      (normalized_mem_cap_target x d n hn S q z hz)
  refine ⟨⟨param q z,hp⟩,?_,rfl⟩
  change P037OutgoingCalibration.capSign x d n (capIndex x d n q)
    (rawC (.inl (capIndex x d n q)) (param q z))=signValue b
  rw [raw_value x d n hn S anchor w hS q z hz]
  exact hb

theorem chart_value (q : actual962FullPiece x d n) (b : Bool) (z : E4)
    (hz : z∈(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain) :
    letI := CS
    (param q).trans (C (.inl (capIndex x d n q),b)) z=coordinates x d n hn S q b z := by
  letI := CS
  change signEquiv b (rawC (.inl (capIndex x d n q)) (param q z))=
    signEquiv b (toRawCoordinates x d n hn S q z)
  rw [raw_value x d n hn S anchor w hS q z hz]

theorem chart_derivative (q : actual962FullPiece x d n) (b : Bool) (z : E4)
    (hz : z∈(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain) :
    letI := CS
    fderiv ℝ ((param q).trans (C (.inl (capIndex x d n q),b))) z=
      (coordinates x d n hn S q b).toContinuousLinearMap := by
  letI := CS
  have he : ((param q).trans (C (.inl (capIndex x d n q),b)) : E4→E4)=ᶠ[𝓝 z]
      coordinates x d n hn S q b := by
    filter_upwards [(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain_open.mem_nhds hz] with y hy
    exact chart_value x d n hn S anchor w hS q b y hy
  exact he.fderiv_eq.trans (coordinates x d n hn S q b).hasFDerivAt.fderiv

theorem positive (q : actual962FullPiece x d n) (b : Bool) (z : E4)
    (hz : z∈(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain)
    (hb : P037OutgoingCalibration.capSign x d n (capIndex x d n q)
      (toRawCoordinates x d n hn S q z)=signValue b) :
    0<(coordinates x d n hn S q b).toLinearMap.det := by
  change 0<((signEquiv b).toLinearMap.comp (toRawCoordinates x d n hn S q).toLinearMap).det
  rw [LinearMap.det_comp,signEquiv_det]
  have h := normalized_calibration x d n hn S q z hz
  simpa only [hb,mul_one] using h

theorem metric (q : actual962FullPiece x d n) (b : Bool) (z : E4)
    (hz : z∈(KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain) (v t : E4) :
    (g).tensor (.inl (capIndex x d n q),b) (coordinates x d n hn S q b z)
      (coordinates x d n hn S q b v) (coordinates x d n hn S q b t)=
      sourceTensor x d n S hn anchor w hS (.inl q) z v t := by
  rw [P037OutgoingOriented.nativeMetric_all_slots]
  simp only [coordinates,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact (normalized_metric_all_slots x d n hn S anchor w.B hS q z hz v t).trans
    (P037OutgoingPaired.normalized_metric x d n S hn anchor w hS q z v t).symm

#print axioms positive
#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPositiveParameter

end
end P043N04CapTargetAssemblyPart6

