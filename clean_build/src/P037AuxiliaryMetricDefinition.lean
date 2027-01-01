import P037GlobalMetricTransport
import P037ActualPhysicalFlat
import P037ActualCylinderMetrics

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AuxiliaryGlobalMetric
open P037GlobalMetric P037MetricGluing P037OriginalFlat P037ActualNative P037Postings
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG25Canonical
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

section Incoming
local notation "N" => ActualIncomingNativeCap x d
local notation "Tail" => P037IncomingShort.ShortTail B.gamma

def incomingTensor (p : N) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  tangentTensor (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS) p

end Incoming

section Outgoing
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => OutgoingBoundary x d n × gg40SignedTailTime B.gamma
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingTensor (p : N) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  tangentTensor (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) p

end Outgoing

#print axioms incomingTensor
#print axioms outgoingTensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AuxiliaryGlobalMetric
