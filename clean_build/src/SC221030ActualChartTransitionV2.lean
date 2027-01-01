import SC221030ActualLocalClosedPullbackV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
 (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
theorem original_chart_transition (k : ℕ) (a : SC01.PointForms (M:=M) I k)
 (p q : M) {z : E} (hz : z ∈ SC01.mapDomain I I id p q) :
 SC01.nativeCoordinate I k a p z =
 (SC01.nativeCoordinate I k a q (SC01.coordMap I I id p q z)).compContinuousLinearMap
 (fderivWithin ℝ (SC01.coordMap I I id p q) (SC01.mapDomain I I id p q) z) := by
 simpa only [SC01.rawPullback_id] using
   SC01.nativeCoordinate_rawPullback I I contMDiff_id p q k a hz
#print axioms original_chart_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
