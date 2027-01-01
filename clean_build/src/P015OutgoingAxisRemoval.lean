import P015SameWitness
import P012OutgoingNativeAccessors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Dots.SharedGeometry
open GG02

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

/-- The original physical tuple already proves removal of its own branch axis
inside EVERY actual open cap domain, with its unchanged metric. -/
theorem sameOutgoing_full_open_axis_removal
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) (a b : CapFilledCarrier x d n)
    (ha : a ∉ range (capBranchInclusion x d n))
    (hb : b ∉ range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g
      ((U : Set (CapFilledCarrier x d n)) \ range (capBranchInclusion x d n)) a b =
    ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g U a b := by
  letI := capFilledChartedSpace x d n hn
  exact (outgoing811_physical_full_piece x d n S hn anchor B.g B.sigma B.nu B.W B.V
    B.physical U _ rfl a b ha hb).1

/-- Actual endpoint-preserving punctured paths approximate every full-domain
path length. The domain may be any original open subset used by raw translation. -/
theorem sameOutgoing_full_open_path_approximation
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) (a b : CapFilledCarrier x d n)
    (ha : a ∉ range (capBranchInclusion x d n))
    (hb : b ∉ range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ∀ l : ℝ, ambientPathLength (modelWithCornersEuclideanHalfSpace 4) B.g U a b l →
      ∃ L : ℕ → ℝ,
        (∀ j, ambientPathLength (modelWithCornersEuclideanHalfSpace 4) B.g
          ((U : Set (CapFilledCarrier x d n)) \ range (capBranchInclusion x d n)) a b (L j)) ∧
        (∀ j, |L j-l| < 1 / ((j : ℝ)+1)) ∧ Tendsto L atTop (𝓝 l) := by
  letI := capFilledChartedSpace x d n hn
  exact (outgoing811_physical_full_piece x d n S hn anchor B.g B.sigma B.nu B.W B.V
    B.physical U _ rfl a b ha hb).2

#print axioms sameOutgoing_full_open_axis_removal
#print axioms sameOutgoing_full_open_path_approximation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
