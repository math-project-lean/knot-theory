import KnotHolonomy.ContractRevision20261109.SourceCapAmbientNativeMetric
import KnotHolonomy.ContractRevision20261109.SourceOpenMetricRestriction

/-! Scalar bilinear readback of the SAME actual metric under its actual
open inclusion. No derivative or metric is replaced by a new input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAmbientMetricReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric SourceActualCapNativeRootMetric
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph SourceCapBranchedCarrier
open SourceCapBoundaryRootData SourceCapAmbientMetricCoordinates SourceCapAmbientNativeMetric
open SourceOpenMetricRestriction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem capAmbientNativeTensor_restrict (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capAmbientNativeTensor x d n hn p R y.val
      (mfderiv (𝓡∂ 4) (𝓡∂ 4)
        (Subtype.val : capFilledSmoothTubeImage x d n hn p → CapFilledCarrier x d n) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4)
        (Subtype.val : capFilledSmoothTubeImage x d n hn p → CapFilledCarrier x d n) y v) =
      capFilledNativeTensor x d n hn p R.root y u v := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  exact open_restrict_metric (𝓡∂ 4) CollarNormalModel
    (capFilledSmoothTubeImage x d n hn p)
    (capAmbientCollarCoordinates x d n hn p) (capFilledCollarCoordinates x d n hn p)
    (fun a => (capAmbientCollarCoordinates_value x d n hn p a).symm)
    (capNativeRootTensor x d R.root) y
    ((capAmbientCollarCoordinates_smoothAt x d n hn p y hy).mdifferentiableAt (by simp)) u v

#print axioms capAmbientNativeTensor_restrict
end KnotHolonomy.ContractRevision20261109.SourceCapAmbientMetricReadback
