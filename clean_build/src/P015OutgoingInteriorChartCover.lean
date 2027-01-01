import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceInteriorEuclideanCharts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Every original interior cap point belongs to its own genuine Euclidean
interior chart. This includes ramification-axis points. -/
theorem outgoingInterior_mem_euclideanChart (p : CapFilledCarrier x d n)
    (hp : p ∈ capInteriorOpen x d n hn) :
    letI := capFilledChartedSpace x d n hn
    p ∈ (euclideanChart (modelWithCornersEuclideanHalfSpace 4) p).source := by
  letI := capFilledChartedSpace x d n hn
  exact euclideanChart_mem_source (modelWithCornersEuclideanHalfSpace 4) p
    ((capInteriorOpen_mem x d n hn p).mp hp)

/-- The full native interior is covered by the original Euclidean charts. -/
theorem outgoingInterior_exists_euclideanChart (p : CapFilledCarrier x d n)
    (hp : p ∈ capInteriorOpen x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ∃ q : CapFilledCarrier x d n,
      p ∈ (euclideanChart (modelWithCornersEuclideanHalfSpace 4) q).source := by
  letI := capFilledChartedSpace x d n hn
  exact ⟨p,outgoingInterior_mem_euclideanChart x d n hn p hp⟩

#print axioms outgoingInterior_exists_euclideanChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
