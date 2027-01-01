import KnotHolonomy.ContractRevision20261109.SourceCapAxisChartCompatibility
import KnotHolonomy.ContractRevision20261109.SourceCapCoverAxisCompatibility

/-!
The SAME actual filled cyclic cover, with its original constructed final
topology, is now a smooth H4 manifold with boundary. All four chart-pair
cases are supplied on their actual overlaps. This is not an analytic
bundle, Sobolev domain, Hodge theorem, or whole 03.06 completion claim.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledSmoothManifold
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapSmoothChartReadback SourceCapAxisChartCompatibility
open SourceCapCoverChartReadback SourceCapAxisCoverCompatibility SourceCapCoverAxisCompatibility

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFilledIsManifold (n : ℕ) (hn : 0<n) :
    letI := capFilledChartedSpace x d n hn
    IsManifold (𝓡∂ 4) ∞ (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  apply isManifold_of_contDiffOn
  rintro e f ⟨z,rfl⟩ ⟨w,rfl⟩
  cases z with
  | inl u =>
    cases w with
    | inl v => exact capCoverChartTransition_contDiffOn x d n u v
    | inr q =>
      exact model_extended_contDiffOn_of_smoothOn (𝓡∂ 4)
        (capCoverAxisTransition_smoothOn x d n hn q u)
  | inr p =>
    cases w with
    | inl v =>
      exact model_extended_contDiffOn_of_smoothOn (𝓡∂ 4)
        (capAxisCoverTransition_smoothOn x d n hn p v)
    | inr q => exact capAxisChartTransition_contDiffOn x d n hn p q

#print axioms capFilledIsManifold
end KnotHolonomy.ContractRevision20261109.SourceCapFilledSmoothManifold
