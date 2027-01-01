import P037PostedBandCoordinates

/-! The local reflection above is now identified with the chart expression
of the actual global cap/cylinder partial diffeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
open P037OpenPartial P037BandPoints P037MetricGluing P037BandMaps P037NativeAtlas
open P037OutgoingCalibration Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG41 Geometry.GG25Canonical P037ActualNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)


theorem incomingCapCylinder_chart_value (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z∈(incomingTransition x d n hn S anchor B ia).source) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    incomingCapCylinder x d n hn S anchor B ((incomingActualChart x d n hn S anchor B ia).symm z) =
      (incomingCylinderChartE4 (ia.1,-ia.2)).symm (incomingTransition x d n hn S anchor B ia z) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hs := incomingGlobalTransition_source x d n hn S anchor B ia z hz
  have hi := (incomingCylinderChartE4 (ia.1,-ia.2)).left_inv hs.2
  exact hi.symm.trans (congrArg (incomingCylinderChartE4 (ia.1,-ia.2)).symm
    (incomingGlobalTransition_value x d n hn S anchor B ia z))

theorem incomingActualChart_inverse_in_band (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z∈(incomingTransition x d n hn S anchor B ia).source) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (incomingActualChart x d n hn S anchor B ia).symm z ∈ IncomingCapBand x d n hn S anchor B := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hs := (incomingGlobalTransition_source x d n hn S anchor B ia z hz).1.2
  exact Eq.mp (congrArg (fun a => (incomingActualChart x d n hn S anchor B ia).symm z ∈ a)
    (incomingCapCylinder_source x d n hn S anchor B)) hs

theorem outgoingCapCylinder_chart_value (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z∈(outgoingTransition x d n hn S anchor B ia).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingCapCylinder x d n hn S anchor B hS
      ((P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia)).symm z) =
      (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2)).symm
        (outgoingTransition x d n hn S anchor B ia z) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hs := outgoingGlobalTransition_source x d n hn S anchor B hS ia z hz
  have hi := (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2)).left_inv hs.2
  exact hi.symm.trans (congrArg (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2)).symm
    (outgoingGlobalTransition_value x d n hn S anchor B hS ia z))

theorem outgoingActualChart_inverse_in_band (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z∈(outgoingTransition x d n hn S anchor B ia).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia)).symm z ∈
      OutgoingCapBand x d n hn S anchor B := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hs := (outgoingGlobalTransition_source x d n hn S anchor B hS ia z hz).1.2
  exact Eq.mp (congrArg (fun a =>
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia)).symm z ∈ a)
    (outgoingCapCylinder_source x d n hn S anchor B hS)) hs

#print axioms incomingCapCylinder_chart_value
#print axioms outgoingCapCylinder_chart_value
#print axioms incomingActualChart_inverse_in_band
#print axioms outgoingActualChart_inverse_in_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
