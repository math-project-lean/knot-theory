import KnotHolonomy.ContractRevision20261109.SourceCapMetricCommonOpen

/-! Actual punctured overlap equality of two independently generated
local roots. Both use the SAME original-S physical map and metric. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedOverlap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapPuncturedSphereMetric
open SourceCapAmbientNativeMetric SourceCapMetricOpenRestriction SourceMetricPullbackCalculus
open SourceCapCommonMetricRestriction SourceOpenRestrictionCalculus SourceCapMetricCommonOpen
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapBranchedCarrier SourceCapBranchedTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capMetricOverlapOpen (p q : CapSurface x) (R Q : CapMetricRootData x d n) :
    TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  capAmbientMetricWindow x d n hn p R ⊓ capAmbientMetricWindow x d n hn q Q

def capPuncturedMetricOverlapOpen (p q : CapSurface x) (R Q : CapMetricRootData x d n) :
    TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  capMetricOverlapOpen x d n hn p q R Q ⊓
    ⟨range (capCoverInclusion x d n),capCoverInclusion_range_isOpen x d n⟩

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capAmbientNativeTensor_punctured_overlap (p q : CapSurface x) (R Q : CapMetricRootData x d n)
    (z : CapFilledCarrier x d n)
    (hp : z ∈ capAmbientMetricWindow x d n hn p R)
    (hq : z ∈ capAmbientMetricWindow x d n hn q Q)
    (hz : z ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
      capAmbientNativeTensor x d n hn p R z u v = capAmbientNativeTensor x d n hn q Q z u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  let U := capPuncturedMetricOverlapOpen x d n hn p q R Q
  let y : U := ⟨z,⟨⟨hp,hq⟩,hz⟩⟩
  have he := capAmbientNativeTensor_eq_on_open x d n hn S hS p q R Q U
    (fun a => a.property.1.1) (fun a => a.property.1.2) (fun a => a.property.2) y
  exact congrArg (fun L => L u v) he

#print axioms capAmbientNativeTensor_punctured_overlap
end KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedOverlap
