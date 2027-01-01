import P015OutgoingRegularNormalization
import P037ProductMetricSmooth

/-! Literal original SOURCE points of the two full native product channels,
with both actual tangent slots and the unchanged physical metric. The
regular locus here is exactly the original complement; the native divisor
continues to use the retained original full-cover ports. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41Original Geometry.GG41 Geometry.GG41Product
open Geometry.GG41OutgoingRegularMetric Geometry.P012IncomingFrame
open P037MetricGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBoundaryNative001
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm NativeProductEndCoordinateChart

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]
local notation "JO" => OutgoingNativeProductModel
local notation "JI" => SphereTimeModel
local notation "JF" => Completion.ambientEndModel
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def outgoingPhysicalParameter (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    Complement d.representative × Completion.PositiveTime :=
  (outgoingRegularBoundarySphere x d n p.1,p.2)

def incomingPhysicalParameter (p : Complement unknotRepresentative × Completion.PositiveTime) :
    Complement unknotRepresentative × Completion.PositiveTime :=
  (incomingNativeBoundaryMap n p.1,p.2)

def outgoingSourcePoint (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) : Complement S.completion :=
  nativeProductEndPoint S.completion true (outgoingPhysicalParameter x d n p)

def incomingSourcePoint (p : Complement unknotRepresentative × Completion.PositiveTime) : Complement S.completion :=
  nativeProductEndPoint S.completion false (incomingPhysicalParameter n p)

include hn in
theorem outgoingPhysicalParameter_smooth :
    ContMDiff JO JF ∞ (outgoingPhysicalParameter x d n) :=
  (outgoingRegularBoundarySphere_smooth x d n hn).prodMap contMDiff_id

theorem incomingPhysicalParameter_smooth :
    ContMDiff JI JF ∞ (incomingPhysicalParameter n) :=
  (incomingNativeBoundaryMap_smooth n).prodMap contMDiff_id

include hn in
theorem outgoingPhysicalParameter_derivative
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (v : Geometry.GG41Product.Model) :
    mfderiv JO JF (outgoingPhysicalParameter x d n) p v =
      (mfderiv 𝓘(ℝ,BoundaryCoord) (𝓡 3) (outgoingRegularBoundarySphere x d n) p.1 v.1,v.2) := by
  change mfderiv JO JF (Prod.map (outgoingRegularBoundarySphere x d n) id) p v = _
  rw [mfderiv_prodMap ((outgoingRegularBoundarySphere_smooth x d n hn p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id,mfderiv_id]
  rfl

theorem incomingPhysicalParameter_derivative
    (p : Complement unknotRepresentative × Completion.PositiveTime) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv JI JF (incomingPhysicalParameter n) p v =
      (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) p.1 v.1,v.2) := by
  change mfderiv JI JF (Prod.map (incomingNativeBoundaryMap n) id) p v = _
  rw [mfderiv_prodMap ((incomingNativeBoundaryMap_smooth n p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id,mfderiv_id]
  rfl

include hn in
theorem outgoingSourcePoint_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff JO (𝓡 4) ∞ (outgoingSourcePoint x d n S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (nativeProductEndPoint_contMDiff S.completion true).comp
    (outgoingPhysicalParameter_smooth x d n hn)

theorem incomingSourcePoint_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff JI (𝓡 4) ∞ (incomingSourcePoint x d n S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (nativeProductEndPoint_contMDiff S.completion false).comp
    (incomingPhysicalParameter_smooth n)

include hS in
/-- The full incoming boundary tensor reads the actual physical n-fold
boundary map on the original complement, at its retained reference slice. -/
theorem incomingBoundary_original_metric
    (y : Complement unknotRepresentative) (u v : EuclideanSpace ℝ (Fin 3)) :
    incomingNativeBoundaryTensor x d S hn y.val u v =
      patchedConeInner unknotRepresentative (n:ℝ) (incomingNativeBoundaryMap n y)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) y u)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) y v) := by
  have h := incomingNativeProductTensor_punctured x d S hS hn
    (y,incomingBoundaryReferenceTime x d) (incomingBoundaryReferenceTime_small x d) (u,0) (v,0)
  change incomingNativeBoundaryTensor x d S hn y.val u v = _ at h
  simpa only [mul_zero,zero_add] using h

include hS in
theorem outgoingSourcePoint_metric
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (ht : 1<p.2.val)
    (u v : Geometry.GG41Product.Model) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (outgoingSourcePoint x d n S p)
      (mfderiv JO (𝓡 4) (outgoingSourcePoint x d n S) p u)
      (mfderiv JO (𝓡 4) (outgoingSourcePoint x d n S) p v) =
      productForm (outgoingBoundaryMetric x d n hn B.g p.1.val) u v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd (a : Geometry.GG41Product.Model) :
      mfderiv JO (𝓡 4) (outgoingSourcePoint x d n S) p a =
      mfderiv JF (𝓡 4) (nativeProductEndPoint S.completion true) (outgoingPhysicalParameter x d n p)
        (mfderiv JO JF (outgoingPhysicalParameter x d n) p a) :=
    mfderiv_comp_apply p
      ((nativeProductEndPoint_contMDiff S.completion true).mdifferentiableAt (by simp))
      ((outgoingPhysicalParameter_smooth x d n hn).mdifferentiableAt (by simp)) a
  rw [hd u,hd v,outgoingPhysicalParameter_derivative x d n hn,outgoingPhysicalParameter_derivative x d n hn]
  have h := nativeProductEndPoint_metric S.completion n S.metricData hS.metric true
    (outgoingPhysicalParameter x d n p) ht
    (mfderiv JO JF (outgoingPhysicalParameter x d n) p u)
    (mfderiv JO JF (outgoingPhysicalParameter x d n) p v)
  rw [outgoingPhysicalParameter_derivative x d n hn,outgoingPhysicalParameter_derivative x d n hn] at h
  have hb := outgoingRegularBoundary_spatial_metric x d n S hn anchor B hS p.1 u.1 v.1
  change _ = outgoingBoundaryMetric x d n hn B.g p.1.val u.1 v.1 + u.2*v.2
  rw [hb]
  exact h.trans (add_comm _ _)

include hS in
theorem incomingSourcePoint_metric
    (p : Complement unknotRepresentative × Completion.PositiveTime) (ht : 1<p.2.val)
    (u v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (incomingSourcePoint x d n S p)
      (mfderiv JI (𝓡 4) (incomingSourcePoint x d n S) p u)
      (mfderiv JI (𝓡 4) (incomingSourcePoint x d n S) p v) =
      realProductForm (incomingNativeBoundaryTensor x d S hn p.1.val) u v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd (a : EuclideanSpace ℝ (Fin 3) × ℝ) :
      mfderiv JI (𝓡 4) (incomingSourcePoint x d n S) p a =
      mfderiv JF (𝓡 4) (nativeProductEndPoint S.completion false) (incomingPhysicalParameter n p)
        (mfderiv JI JF (incomingPhysicalParameter n) p a) :=
    mfderiv_comp_apply p
      ((nativeProductEndPoint_contMDiff S.completion false).mdifferentiableAt (by simp))
      ((incomingPhysicalParameter_smooth n).mdifferentiableAt (by simp)) a
  rw [hd u,hd v,incomingPhysicalParameter_derivative,incomingPhysicalParameter_derivative]
  have h := nativeProductEndPoint_metric S.completion n S.metricData hS.metric false
    (incomingPhysicalParameter n p) ht
    (mfderiv JI JF (incomingPhysicalParameter n) p u)
    (mfderiv JI JF (incomingPhysicalParameter n) p v)
  rw [incomingPhysicalParameter_derivative,incomingPhysicalParameter_derivative] at h
  have hb := incomingBoundary_original_metric x d n hn S hS p.1 u.1 v.1
  change _ = incomingNativeBoundaryTensor x d S hn p.1.val u.1 v.1 + u.2*v.2
  rw [hb]
  exact h.trans (add_comm _ _)

#print axioms outgoingSourcePoint_metric
#print axioms incomingSourcePoint_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
