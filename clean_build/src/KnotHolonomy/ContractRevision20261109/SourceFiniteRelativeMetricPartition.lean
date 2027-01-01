import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A finite partition for relative metric extension on a compact
manifold with corners. The distinguished open set covers the prescribed
closed set. Every remaining chart is chosen away from that closed set. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricPartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

def relativeMetricCover (B : Set M) (U : TopologicalSpace.Opens M) : Option M → Set M
  | none => U
  | some p => (chartAt H p).source ∩ Bᶜ

theorem relativeMetricCover_open (B : Set M) (hB : IsClosed B)
    (U : TopologicalSpace.Opens M) (i : Option M) :
    IsOpen (relativeMetricCover (H := H) B U i) := by
  cases i with
  | none => exact U.isOpen
  | some p => exact (chartAt H p).open_source.inter hB.isOpen_compl

theorem relativeMetricCover_covers (B : Set M) (U : TopologicalSpace.Opens M)
    (hBU : B ⊆ U) : univ ⊆ ⋃ i, relativeMetricCover (H := H) B U i := by
  intro z _
  by_cases hz : z ∈ U
  · exact mem_iUnion_of_mem none hz
  · exact mem_iUnion_of_mem (some z) ⟨mem_chart_source H z,fun hB => hz (hBU hB)⟩

theorem exists_finite_relative_metric_partition (B : Set M) (hB : IsClosed B)
    (U : TopologicalSpace.Opens M) (hBU : B ⊆ U) :
    ∃ t : Finset (Option M),
      ∃ ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ,
        ρ.IsSubordinate (fun i => relativeMetricCover (H := H) B U i.val) := by
  classical
  obtain ⟨t,ht⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover
    (relativeMetricCover (H := H) B U) (relativeMetricCover_open B hB U)
    (relativeMetricCover_covers B U hBU)
  refine ⟨t,?_⟩
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : {i : Option M // i ∈ t} => relativeMetricCover (H := H) B U i.val)
    (fun i => relativeMetricCover_open B hB U i.val)
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hz)
  obtain ⟨hit,hz⟩ := mem_iUnion.mp hi
  exact mem_iUnion_of_mem ⟨i,hit⟩ hz

#print axioms exists_finite_relative_metric_partition
end KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricPartition
