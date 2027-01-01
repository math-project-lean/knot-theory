import KnotHolonomy.ContractRevision20261109.SourceCapCommonMetricRestriction
import KnotHolonomy.ContractRevision20261109.SourceOpenMetricEquality

/-! Two actual full local metric fields agree on every punctured open
restriction. Both restricted fields pull back the SAME original-S
metric along the literal same physical map. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricCommonOpen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapPuncturedSphereMetric
open SourceCapAmbientNativeMetric SourceCapMetricOpenRestriction SourceMetricPullbackCalculus
open SourceCapCommonMetricRestriction SourceOpenMetricEquality
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capAmbientNativeTensor_eq_on_open (p q : CapSurface x) (R Q : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW₁ : ∀ a : U, a.val ∈ capAmbientMetricWindow x d n hn p R)
    (hW₂ : ∀ a : U, a.val ∈ capAmbientMetricWindow x d n hn q Q)
    (hC : ∀ a : U, a.val ∈ range (capCoverInclusion x d n)) (y : U) :
    letI := capFilledChartedSpace x d n hn
    capAmbientNativeTensor x d n hn p R y.val = capAmbientNativeTensor x d n hn q Q y.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine open_metric_eq_at (𝓡∂ 4) U (capAmbientNativeTensor x d n hn p R)
    (capAmbientNativeTensor x d n hn q Q) y ?_
  intro a b
  let c₁ := capOpenToSphere x d n hn p R U hW₁ hC
  let c₂ := capOpenToSphere x d n hn q Q U hW₂ hC
  have hc : c₁ = c₂ := by
    funext z
    apply Subtype.ext
    exact (capOpenToSphere_val x d n hn p R U hW₁ hC z).trans
      (capOpenToSphere_val x d n hn q Q U hW₂ hC z).symm
  exact (capAmbientNativeTensor_common_on_open x d n hn S hS p R U hW₁ hC y a b).trans
    ((metric_pullback_congr (𝓡∂ 4) (𝓡∂ 4) c₁ c₂ hc
      (capPuncturedSphereTensor x d n hn S) y a b).trans
        (capAmbientNativeTensor_common_on_open x d n hn S hS q Q U hW₂ hC y a b).symm)

#print axioms capAmbientNativeTensor_eq_on_open
end KnotHolonomy.ContractRevision20261109.SourceCapMetricCommonOpen
