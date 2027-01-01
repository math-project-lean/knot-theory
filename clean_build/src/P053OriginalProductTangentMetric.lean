import KnotHolonomy.P002I02.OriginalNativeMetric
import P037OriginalProductTangent

/-! Actual tangent comparison of the original full native atlas and the
literal end product coordinates. Both maps land in the same original
physical tangent space. Their invertibility follows from positivity of the
original metric, and the metric comparison is an equality, without a new
boundedness or isometry premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

def originalNativeTangentEquiv (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (originalNativePoint S i z) := by
  let L := originalNativeTangent S i z
  have hL : Bijective L := actualMetricPullback_bijective_of_positive S.metricData.metric
    (originalNativePoint S i z) L.toLinearMap (fun v hv => by
      change 0 < S.metricData.metric.tensor (originalNativePoint S i z)
        (originalNativeTangent S i z v) (originalNativeTangent S i z v)
      rw [← originalNativeMetricTensor_eq_original S hS i z v v]
      exact originalNativeMetricTensor_positive S i z.val z.property.1 v hv)
  exact (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

@[simp] theorem originalNativeTangentEquiv_apply
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Model 4) :
    originalNativeTangentEquiv S hS i z v = originalNativeTangent S i z v := rfl

#print axioms originalNativeTangentEquiv
end KnotHolonomy.P002I02

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalProductMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037OriginalProduct P037ActualNative
open KnotHolonomy.P002I02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def incomingChange (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ht : 1 < p.2.val) (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z = (p.1.val,p.2.val)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 ≃L[ℝ] E4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (incomingChartTangentEquiv x d n hn S hS p ht ia z hz hb).trans
    (originalNativeTangentEquiv S hS i zi).symm

theorem incoming_metric (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ht : 1 < p.2.val) (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z = (p.1.val,p.2.val))
    (hq : originalNativePoint S i zi = incomingSourcePoint x d n S p) (v w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    originalNativeMetricTensor S i zi.val
      (incomingChange x d n hn S hS i zi p ht ia z hz hb v)
      (incomingChange x d n hn S hS i zi p ht ia z hz hb w) =
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z v w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he (v : E4) : originalNativeTangent S i zi
      (incomingChange x d n hn S hS i zi p ht ia z hz hb v) =
        incomingChartTangent x d n S p ia z v := by
    change originalNativeTangentEquiv S hS i zi
      ((originalNativeTangentEquiv S hS i zi).symm
        (incomingChartTangentEquiv x d n hn S hS p ht ia z hz hb v)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [originalNativeMetricTensor_eq_original S hS i zi,he v,he w,hq]
  exact (incomingChartTangent_metric x d n hn S hS p ht ia z hb v w).symm

def outgoingChange (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ht : 1 < p.2.val) (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 ≃L[ℝ] E4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (outgoingChartTangentEquiv x d n hn S hS anchor B p ht ia z hz hb).trans
    (originalNativeTangentEquiv S hS i zi).symm

theorem outgoing_metric (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ht : 1 < p.2.val) (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val))
    (hq : originalNativePoint S i zi = outgoingSourcePoint x d n S p) (v w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    originalNativeMetricTensor S i zi.val
      (outgoingChange x d n hn S hS anchor B i zi p ht ia z hz hb v)
      (outgoingChange x d n hn S hS anchor B i zi p ht ia z hz hb w) =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor ia z v w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he (v : E4) : originalNativeTangent S i zi
      (outgoingChange x d n hn S hS anchor B i zi p ht ia z hz hb v) =
        outgoingChartTangent x d n hn S p ia z v := by
    change originalNativeTangentEquiv S hS i zi
      ((originalNativeTangentEquiv S hS i zi).symm
        (outgoingChartTangentEquiv x d n hn S hS anchor B p ht ia z hz hb v)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [originalNativeMetricTensor_eq_original S hS i zi,he v,he w,hq]
  exact (outgoingChartTangent_metric x d n hn S hS anchor B p ht ia z hb v w).symm

#print axioms incoming_metric
#print axioms outgoing_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalProductMetric
