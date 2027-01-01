import P043OrientedMetricRechart
import P043RotationOutgoingCapParameter
import P037PairedNativeAtlas

/-! Exact outgoing normalized cap metric, including the branch divisor,
read through the genuine auxiliary partial posting and both tangent slots. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCapMetricReadback
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OutgoingOriginalCap P037NativeAtlas
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "Ccov" => P037OutgoingAtlas.charts_cover x d n hn S anchor B
local notation "A" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "D" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "Dcov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "g0" => P037OutgoingMetric.nativeMetric x d n hn S anchor B hS
local notation "g1" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor B hS
local notation "Q" q => toRawCoordinates x d n hn S q
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def tensor (q : actual962FullPiece x d n) :=
  letI := CS
  P043PartialMetricRechart.tensor (𝓡 4) D Dcov g1 (param q).symm

theorem change_value (q : actual962FullPiece x d n) (z : E4) :
    letI := CS
    z∈(param q).source →
    P043PartialMetricRechart.changeChart (𝓡 4) C (param q).symm
      (.inl (capIndex x d n q)) z=(Q q) z := by
  letI := CS
  intro hz
  exact (C (.inl (capIndex x d n q))).right_inv hz.2

theorem change_derivative (q : actual962FullPiece x d n) (z : E4) :
    letI := CS
    z∈(param q).source →
    fderiv ℝ (P043PartialMetricRechart.changeChart (𝓡 4) C (param q).symm
      (.inl (capIndex x d n q))) z=(Q q).toContinuousLinearMap := by
  letI := CS
  intro hz
  have he : (P043PartialMetricRechart.changeChart (𝓡 4) C (param q).symm
      (.inl (capIndex x d n q)) : E4→E4)=ᶠ[𝓝 z] Q q := by
    filter_upwards [(param q).open_source.mem_nhds hz] with y hy
    exact change_value x d n hn S anchor B hS q y hy
  exact he.fderiv_eq.trans (Q q).toContinuousLinearMap.fderiv

theorem normalized_tensor (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) (v w : E4) :
    tensor x d n hn S anchor B hS q z v w=
      GG08Reentry1031.outgoing1031Tensor x d n S hn B.g q z v w := by
  letI := CS
  have hp := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor B hS q z hz
  have hc : z∈(P043PartialMetricRechart.changeChart (𝓡 4) C (param q).symm
      (.inl (capIndex x d n q))).source := by
    refine ⟨hp,?_⟩
    exact (C (.inl (capIndex x d n q))).map_target hp.2
  have hraw : P043PartialMetricRechart.tensor (𝓡 4) C Ccov g0 (param q).symm z v w=
      GG08Reentry1031.outgoing1031Tensor x d n S hn B.g q z v w := by
    rw [P043PartialMetricRechart.tensor_chart (𝓡 4) C Ccov g0 (param q).symm
      (.inl (capIndex x d n q)) z hc v w,
      change_value x d n hn S anchor B hS q z hp,
      change_derivative x d n hn S anchor B hS q z hp]
    exact normalized_metric_all_slots x d n hn S anchor B hS q z hz v w
  exact (P043OrientedMetricRechart.chartTensor_read (𝓡 4) C A Ccov g0 (param q).symm z v w).trans hraw

#print axioms normalized_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCapMetricReadback
end
