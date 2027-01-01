import KnotHolonomy.ContractRevision20261109.SourceFiniteChartMeasurePartition
import KnotHolonomy.ContractRevision20261109.SourceMeasurePartitionReconstruction

/-! Two measures agreeing on the actual members of a point-indexed open
cover agree globally. The finite subordinate smooth partition is supplied
from compactness, without a finiteness premise on either measure. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceOpenCoverMeasureUnique
open SourceFiniteChartMeasurePartition SourceMeasurePartitionReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

include I in
theorem measure_eq_of_restrict_point_cover (U : M → Set M) (hU : ∀ p,IsOpen (U p))
    (hcover : ∀ p,p∈U p) (σ τ : Measure M)
    (hlocal : ∀ p,σ.restrict (U p)=τ.restrict (U p)) : σ=τ := by
  classical
  obtain ⟨t,ht⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover U hU
    (by intro z _;exact mem_iUnion_of_mem z (hcover z))
  have hc : (univ : Set M)⊆⋃ p : {p : M // p∈t},U p.val := by
    intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hit,hz⟩ := mem_iUnion.mp hp
    exact mem_iUnion_of_mem ⟨p,hit⟩ hz
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun p : {p : M // p∈t} => U p.val) (fun p => hU p.val) hc
  let χ := chartPartitionDensity I ρ
  have hz : ∀ i z,z∉U i.val→χ i z=0 := by
    intro i z hn
    have he : ρ i z=0 := by
      by_contra hne
      exact hn (hρ i (subset_tsupport _ (mem_support.mpr hne)))
    simp only [χ,chartPartitionDensity,he,ENNReal.ofReal_zero]
  let ν : M → Measure M := fun p => σ.restrict (U p)
  have he : ∀ ζ : Measure M,(∀ p,ζ.restrict (U p)=ν p)→
      ζ=SourceFiniteDensityMeasureGluing.finiteDensityMeasure ν Subtype.val χ := by
    intro ζ hζ
    exact measure_eq_finiteDensityMeasure ζ ν U Subtype.val χ
      (fun p => (hU p).measurableSet) (fun i => chartPartitionDensity_measurable I ρ i)
      hz (fun z => chartPartitionDensity_sum I ρ z) (fun i => hζ i.val)
  exact (he σ (fun _ => rfl)).trans (he τ (fun p => (hlocal p).symm)).symm

#print axioms measure_eq_of_restrict_point_cover
end KnotHolonomy.ContractRevision20261109.SourceOpenCoverMeasureUnique
