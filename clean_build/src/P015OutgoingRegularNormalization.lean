import P015OutgoingRegularPhysicalMetric
import P015OutgoingRawProductDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm NativeProductEndCoordinateChart
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.SharedGeometry
open GG41OutgoingRegularMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
include hS

/-- The actual regular boundary tensor is the unchanged physical spatial
factor, evaluated in both actual boundary derivative slots. -/
theorem outgoingRegularBoundary_spatial_metric
    (y : outgoingRegularBoundaryOpen x d n) (u v : Fin 3 → ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    outgoingBoundaryMetric x d n hn B.g y.val u v =
      patchedConeInner d.representative (n:ℝ) (outgoingRegularBoundarySphere x d n y)
        (mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 3)
          (outgoingRegularBoundarySphere x d n) y u)
        (mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 3)
          (outgoingRegularBoundarySphere x d n) y v) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let b := outgoingRegularBoundarySphere x d n
  let q := outgoingRegularBoundaryEnd x d n
  have hb := outgoingRegularBoundarySphere_smooth x d n hn
  have hq := outgoingRegularBoundaryEnd_smooth x d n hn
  have h := congrArg (fun T => T y u v)
    (outgoingRegularBoundary_original_metric x d n S hn anchor B hS)
  have hc := smoothTensorPullback_comp J Completion.ambientEndModel (𝓡 4) q
    (nativeProductEndPoint S.completion true) S.metricData.metric.tensor
    (hq.mdifferentiable (by simp))
    ((nativeProductEndPoint_contMDiff S.completion true).mdifferentiable (by simp))
  have hpoint := congrArg (fun T => T y u v) hc
  have hdU : mfderiv J Completion.ambientEndModel q y u = (mfderiv J (𝓡 3) b y u,0) :=
    outgoingBoundaryEnd_raw_mfderiv x d J b hb y u
  have hdV : mfderiv J Completion.ambientEndModel q y v = (mfderiv J (𝓡 3) b y v,0) :=
    outgoingBoundaryEnd_raw_mfderiv x d J b hb y v
  have hmetric := nativeProductEndPoint_metric S.completion n S.metricData hS.metric true (q y)
    (by change (1:ℝ)<2; norm_num)
    (mfderiv J Completion.ambientEndModel q y u) (mfderiv J Completion.ambientEndModel q y v)
  have hall := h.trans (hpoint.symm.trans hmetric)
  rw [hdU,hdV] at hall
  simpa [q,outgoingRegularBoundaryEnd,b,ASDGeometry.endKnot] using hall

/-- Exact g_boundary+ds² normalization of the literal full accepted regular
product. The boundary point, original cap tensor and original raw time are unchanged. -/
theorem outgoingAcceptedRegular_product_metric
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime B.gamma)
    (u v : GG41Product.Model) :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    smoothTensorPullback OutgoingNativeProductModel (𝓡∂ 4)
      (outgoingAcceptedRegularCap x d n B.gamma B.gamma_lt_width.le) B.g z u v =
      GG41Product.productForm (outgoingBoundaryMetric x d n hn B.g z.1.val) u v := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let b := outgoingRegularBoundarySphere x d n
  let p := outgoingAcceptedRegularParameter x d n B.gamma B.gamma_lt_width.le
  let hr := outgoingAcceptedRegularParameter_regular x d n B.gamma B.gamma_lt_width.le
  let q := outgoingOriginalEndParameter x d p hr
  have hb := outgoingRegularBoundarySphere_smooth x d n hn
  have hp := outgoingAcceptedRegularParameter_smooth x d n hn B.gamma B.gamma_lt_width.le
  have h := congrArg (fun T => T z u v)
    (outgoingAcceptedRegularCap_original_metric x d n hn S anchor B)
  have hmetric := outgoingOriginalEndParameter_metric x d OutgoingNativeProductModel p hr S hS hp z u v
  have hdU : mfderiv OutgoingNativeProductModel Completion.ambientEndModel q z u =
      (mfderiv J (𝓡 3) b z.1 u.1,u.2) :=
    outgoingOriginalEndParameter_raw_product_mfderiv x d B.gamma B.gamma_lt_width.le J b hb z u
  have hdV : mfderiv OutgoingNativeProductModel Completion.ambientEndModel q z v =
      (mfderiv J (𝓡 3) b z.1 v.1,v.2) :=
    outgoingOriginalEndParameter_raw_product_mfderiv x d B.gamma B.gamma_lt_width.le J b hb z v
  have hall := h.trans hmetric
  change _ = (mfderiv OutgoingNativeProductModel Completion.ambientEndModel q z u).2 *
      (mfderiv OutgoingNativeProductModel Completion.ambientEndModel q z v).2 +
    patchedConeInner d.representative (n:ℝ) (b z.1)
      (mfderiv OutgoingNativeProductModel Completion.ambientEndModel q z u).1
      (mfderiv OutgoingNativeProductModel Completion.ambientEndModel q z v).1 at hall
  rw [hdU,hdV] at hall
  have hboundary := outgoingRegularBoundary_spatial_metric x d n S hn anchor B hS z.1 u.1 v.1
  change _ = outgoingBoundaryMetric x d n hn B.g z.1.val u.1 v.1 + u.2*v.2
  rw [hboundary]
  exact hall.trans (add_comm _ _)

#print axioms outgoingRegularBoundary_spatial_metric
#print axioms outgoingAcceptedRegular_product_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
