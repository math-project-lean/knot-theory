import P053E29OriginalIncomingPhysicalMetric

/-! Literal metric projections, before a complete paired-selection record
is substituted. Both equalities read existing definitions only. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalMetricProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
open P037IncomingAuxiliary P037IncomingGeometry P037ActualNative P037OriginalFlat
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => incomingMatchedCharts x d S anchor hn B
local notation "cover" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS

theorem metric_tensor_read (z : NativeE 4) :
    (P043IncomingPhysicalMetric.metric x d n hn S anchor B hS).tensor () z =
      P043IncomingPhysicalMetric.radialTensor x d n hn S anchor B hS z := rfl

theorem radial_tensor_read (z : NativeE 4) :
    letI := CS
    P043IncomingPhysicalMetric.radialTensor x d n hn S anchor B hS z =
      P043MetricRechart.tensor (𝓡 4) C cover g L z := rfl

#print axioms metric_tensor_read
#print axioms radial_tensor_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalMetricProjection
