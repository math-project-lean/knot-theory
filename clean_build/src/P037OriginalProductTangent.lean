import P037OriginalProductMetric
import P037ActualCylinderMetrics

/-! Actual SOURCE derivatives in the unchanged full-native cylinder charts.
Invertibility follows from the proved original two-slot metric identity and
the already constructed positive cylinder metric. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037MetricGluing P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]
local notation "JO" => OutgoingNativeProductModel
local notation "JI" => SphereTimeModel
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def outgoingChartTangent (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 →L[ℝ] TangentSpace (𝓡 4) (outgoingSourcePoint x d n S p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (mfderiv JO (𝓡 4) (outgoingSourcePoint x d n S) p).comp
    (mfderiv (𝓡 4) JO (outgoingCylinderChartE4 x d n hn ia).symm z)

include hS in
theorem outgoingChartTangent_metric (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ht : 1<p.2.val) (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val)) (v w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor ia z v w =
      S.metricData.metric.tensor (outgoingSourcePoint x d n S p)
        (outgoingChartTangent x d n hn S p ia z v) (outgoingChartTangent x d n hn S p ia z w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change realProductForm (outgoingBoundaryMetric x d n hn B.g
    ((outgoingCylinderChartE4 x d n hn ia).symm z).1)
    (mfderiv (𝓡 4) JO (outgoingCylinderChartE4 x d n hn ia).symm z v)
    (mfderiv (𝓡 4) JO (outgoingCylinderChartE4 x d n hn ia).symm z w) = _
  rw [congrArg Prod.fst hb]
  exact (outgoingSourcePoint_metric x d n hn S hS anchor B p ht _ _).symm

def outgoingChartTangentEquiv (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ht : 1<p.2.val) (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 ≃L[ℝ] TangentSpace (𝓡 4) (outgoingSourcePoint x d n S p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let L := outgoingChartTangent x d n hn S p ia z
  have hL : Bijective L := actualMetricPullback_bijective_of_positive S.metricData.metric
    (outgoingSourcePoint x d n S p) L.toLinearMap (fun v hv => by
      change 0 < S.metricData.metric.tensor (outgoingSourcePoint x d n S p)
        (outgoingChartTangent x d n hn S p ia z v) (outgoingChartTangent x d n hn S p ia z v)
      rw [←outgoingChartTangent_metric x d n hn S hS anchor B p ht ia z hb v v]
      exact (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).positive ia z hz v hv)
  exact (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

def incomingChartTangent (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ia : IncomingChartIndex × ℝ) (z : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 →L[ℝ] TangentSpace (𝓡 4) (incomingSourcePoint x d n S p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (mfderiv JI (𝓡 4) (incomingSourcePoint x d n S) p).comp
    (mfderiv (𝓡 4) JI (incomingCylinderChartE4 ia).symm z)

include hS in
theorem incomingChartTangent_metric (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ht : 1<p.2.val) (ia : IncomingChartIndex × ℝ) (z : E4)
    (hb : (incomingCylinderChartE4 ia).symm z = (p.1.val,p.2.val)) (v w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z v w =
      S.metricData.metric.tensor (incomingSourcePoint x d n S p)
        (incomingChartTangent x d n S p ia z v) (incomingChartTangent x d n S p ia z w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change realProductForm (incomingNativeBoundaryTensor x d S hn
    ((incomingCylinderChartE4 ia).symm z).1)
    (mfderiv (𝓡 4) JI (incomingCylinderChartE4 ia).symm z v)
    (mfderiv (𝓡 4) JI (incomingCylinderChartE4 ia).symm z w) = _
  rw [congrArg Prod.fst hb]
  exact (incomingSourcePoint_metric x d n hn S hS p ht _ _).symm

def incomingChartTangentEquiv (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ht : 1<p.2.val) (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z = (p.1.val,p.2.val)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 ≃L[ℝ] TangentSpace (𝓡 4) (incomingSourcePoint x d n S p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let L := incomingChartTangent x d n S p ia z
  have hL : Bijective L := actualMetricPullback_bijective_of_positive S.metricData.metric
    (incomingSourcePoint x d n S p) L.toLinearMap (fun v hv => by
      change 0 < S.metricData.metric.tensor (incomingSourcePoint x d n S p)
        (incomingChartTangent x d n S p ia z v) (incomingChartTangent x d n S p ia z v)
      rw [←incomingChartTangent_metric x d n hn S hS p ht ia z hb v v]
      exact (P037CylinderMetric.incomingCylinder x d n hn S hS).positive ia z hz v hv)
  exact (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

#print axioms outgoingChartTangentEquiv
#print axioms incomingChartTangentEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
