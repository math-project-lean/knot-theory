import KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricPartition

/-! An actual finite smooth partition subordinate to the original full
chart cover of a compact manifold with corners. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteChartMeasurePartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

theorem exists_finite_chart_partition :
    ∃ t : Finset M, ∃ ρ : SmoothPartitionOfUnity {p : M // p∈t} I M univ,
      ρ.IsSubordinate (fun p => (chartAt H p.val).source) := by
  classical
  obtain ⟨t,ht⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover
    (fun p : M => (chartAt H p).source) (fun p => (chartAt H p).open_source)
    (by intro z _;exact mem_iUnion_of_mem z (mem_chart_source H z))
  refine ⟨t,?_⟩
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun p : {p : M // p∈t} => (chartAt H p.val).source)
    (fun p => (chartAt H p.val).open_source)
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hz)
  obtain ⟨hit,hz⟩ := mem_iUnion.mp hp
  exact mem_iUnion_of_mem ⟨p,hit⟩ hz

variable [MeasurableSpace M] [BorelSpace M]

def chartPartitionDensity {t : Finset M}
    (ρ : SmoothPartitionOfUnity {p : M // p∈t} I M univ) (i : {p : M // p∈t})
    (z : M) : ℝ≥0∞ := ENNReal.ofReal (ρ i z)

theorem chartPartitionDensity_measurable {t : Finset M}
    (ρ : SmoothPartitionOfUnity {p : M // p∈t} I M univ) (i : {p : M // p∈t}) :
    Measurable (chartPartitionDensity I ρ i) :=
  (ρ i).contMDiff.continuous.measurable.ennreal_ofReal

theorem chartPartitionDensity_sum {t : Finset M}
    (ρ : SmoothPartitionOfUnity {p : M // p∈t} I M univ) (z : M) :
    ∑ i,chartPartitionDensity I ρ i z=1 := by
  classical
  change (∑ i,ENNReal.ofReal (ρ i z))=1
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => ρ.nonneg i z)]
  have hs : (∑ i,ρ i z)=1 := by
    rw [←finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ z)
  rw [hs,ENNReal.ofReal_one]

theorem chartPartitionDensity_zero {t : Finset M}
    (ρ : SmoothPartitionOfUnity {p : M // p∈t} I M univ)
    (hρ : ρ.IsSubordinate (fun p => (chartAt H p.val).source))
    (i : {p : M // p∈t}) (z : M) (hz : z∉(chartAt H i.val).source) :
    chartPartitionDensity I ρ i z=0 := by
  have hzero : ρ i z=0 := by
    by_contra hn
    exact hz (hρ i (subset_tsupport _ (mem_support.mpr hn)))
  simp only [chartPartitionDensity,hzero,ENNReal.ofReal_zero]

#print axioms exists_finite_chart_partition
#print axioms chartPartitionDensity_sum
end KnotHolonomy.ContractRevision20261109.SourceFiniteChartMeasurePartition
