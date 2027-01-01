import KnotHolonomy.ContractRevision20261109.SourceCapMatchedCollarMetric

/-! Every point above the actual ball boundary lies in the matched
metric neighbourhood. For a branch point the boundary test is the norm
of the pushed-in surface, not that of its spherical parametrization. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricBoundaryCoverage
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapBoundaryAxisMetric
open SourceActualCapSphereCollar SourceCapBranchedCarrier SourceCapCoherentNativeMetric
open SourceCapPuncturedSpherePhysical SourceCapMatchedCollarMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capProjectedBoundary : Set (CapFilledCarrier x d n) :=
  {z | ‖(capBranchedProjection x d n z).val‖ = 1}

theorem capBranchBoundary_mem_metricUnion (p : CapSurface x)
    (hp : ‖(sourceCap x d).map p‖ = 1) :
    capBranchInclusion x d n p ∈ capNativeMetricUnion x d n hn := by
  have hb := ((sourceCap x d).norm_eq_one_iff p).mp hp
  have hr : p ∈ range (sourceCapBoundaryMap x d) :=
    (sourceCapBoundaryMap_whole_range x d).symm ▸ hb
  obtain ⟨k,rfl⟩ := hr
  rw [← capBoundaryAxisPoint_actual x d n hn k]
  exact capBoundaryAxisPoint_mem_metricUnion x d n hn k

theorem capProjectedBoundary_subset_matchedCollar :
    capProjectedBoundary x d n ⊆ capMatchedCollarOpen x d n hn := by
  intro z hz
  change ‖(capBranchedProjection x d n z).val‖ = 1 at hz
  cases z with
  | inl e =>
    apply Or.inr
    refine ⟨⟨e,rfl⟩,?_⟩
    exact capSphereCollar_sphere_subset_target x d (by simpa only [mem_sphere,dist_zero_right] using hz)
  | inr p =>
    apply Or.inl
    apply capBranchBoundary_mem_metricUnion x d n hn p
    exact hz

#print axioms capProjectedBoundary_subset_matchedCollar
end KnotHolonomy.ContractRevision20261109.SourceCapMetricBoundaryCoverage
