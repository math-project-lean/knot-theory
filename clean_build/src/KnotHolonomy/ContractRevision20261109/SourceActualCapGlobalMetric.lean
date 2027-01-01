import KnotHolonomy.ContractRevision20261109.SourceCapMetricBoundaryCoverage
import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact
import KnotHolonomy.ContractRevision20261109.SourceRelativeMetricBoundaryGerm

/-! A positive smooth tensor on the SAME actual filled SOURCE cap,
matching the original-S collar metric on one open neighbourhood of the
entire actual projected boundary. The compact cap, its full native
halfspace atlas, and every local metric supplier are constructed inputs
from the original geometry, not added final assumptions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapGlobalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapMatchedCollarMetric SourceCapMetricBoundaryCoverage SourceRelativeMetricBoundaryGerm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem capProjectedBoundary_closed : IsClosed (capProjectedBoundary x d n) := by
  change IsClosed {z : CapFilledCarrier x d n | ‖(capBranchedProjection x d n z).val‖ = 1}
  exact isClosed_eq (continuous_subtype_val.comp (capBranchedProjection_continuous x d n)).norm
    continuous_const

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem exists_capGlobalMatchedMetric (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ g : ∀ z : CapFilledCarrier x d n,
        TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
      (∀ z, ∀ u v : TangentSpace (𝓡∂ 4) z, g z u v = g z v u) ∧
      (∀ z, ∀ u : TangentSpace (𝓡∂ 4) z, u ≠ 0 → 0 < g z u u) ∧
      ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2) ∧
      ∃ V : TopologicalSpace.Opens (CapFilledCarrier x d n),
        capProjectedBoundary x d n ⊆ V ∧ (V : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn ∧
        ∀ z ∈ V, g z = capMatchedCollarTensor x d n hn S k z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_t2Space x d n
  letI := capFilled_compactSpace x d n hn
  exact exists_relative_global_metric (𝓡∂ 4) (capProjectedBoundary x d n)
    (capProjectedBoundary_closed x d n) (capMatchedCollarOpen x d n hn)
    (capProjectedBoundary_subset_matchedCollar x d n hn)
    (capMatchedCollarTensor x d n hn S k)
    (capMatchedCollarTensor_symmetric x d n hn S hS k)
    (capMatchedCollarTensor_positive x d n hn S hS k)
    (capMatchedCollarTensor_quadratic_smooth x d n hn S hS k)

#print axioms exists_capGlobalMatchedMetric
end KnotHolonomy.ContractRevision20261109.SourceActualCapGlobalMetric
