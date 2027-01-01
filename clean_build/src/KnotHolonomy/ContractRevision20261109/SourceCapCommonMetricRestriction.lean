import KnotHolonomy.ContractRevision20261109.SourceCapMetricOpenRestriction

/-! The actual ambient full tensor restricts to the SAME original-S
punctured metric on every actual open overlap. The common map is the
literal ambient inclusion into the previously constructed sphere collar. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapCommonMetricRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapMetricPhysicalReadback
open SourceCapMetricPuncturedCompatibility SourceCapPuncturedSpherePhysical SourceCapPuncturedSphereMetric
open SourceCapAmbientNativeMetric SourceCapMetricOpenRestriction SourceMetricPullbackCalculus
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capAmbientNativeTensor_common_on_open (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ y : U, y.val ∈ range (capCoverInclusion x d n)) (y : U) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capAmbientNativeTensor x d n hn p R y.val
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) y v) =
    capPuncturedSphereTensor x d n hn S (capOpenToSphere x d n hn p R U hW hC y)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capOpenToSphere x d n hn p R U hW hC) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capOpenToSphere x d n hn p R U hW hC) y v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  let T := capOpenToMetricPhysical x d n hn p R U hW hC
  have hT : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) T y :=
    (capOpenToMetricPhysical_smooth x d n hn p R U hW hC y).mdifferentiableAt (by simp)
  have hL := metric_pullback_comp (𝓡∂ 4) (𝓡∂ 4) (𝓡∂ 4) T
    (capMetricWindowToSphere x d n hn p R) (capPuncturedSphereTensor x d n hn S) y hT
    ((capMetricWindowToSphere_smooth x d n hn p R (T y)).mdifferentiableAt (by simp)) u v
  have hR := metric_pullback_comp (𝓡∂ 4) (𝓡∂ 4) (𝓡∂ 4) T
    (capMetricWindowToTube x d n hn p R) (capFilledNativeTensor x d n hn p R.root) y hT
    ((capMetricWindowToTube_smooth x d n hn p R (T y)).mdifferentiableAt (by simp)) u v
  have hP := capMetricWindow_punctured_pullback x d n hn S hS p R (T y)
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) T y u) (mfderiv (𝓡∂ 4) (𝓡∂ 4) T y v)
  exact (capAmbientNativeTensor_open_restrict x d n hn p R U hW y u v).trans
    (hR.trans (hP.symm.trans hL.symm))

#print axioms capAmbientNativeTensor_common_on_open
end KnotHolonomy.ContractRevision20261109.SourceCapCommonMetricRestriction
