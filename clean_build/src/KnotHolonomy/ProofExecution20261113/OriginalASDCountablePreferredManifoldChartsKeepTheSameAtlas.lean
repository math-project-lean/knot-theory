import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCountablePreferredManifoldChartsKeepTheSameAtlas

universe u

set_option linter.style.haveILetI false in
/-- Choose a preferred chart by the first set of a countable open chart cover.
The original atlas and its smooth transition proofs give the same manifold. -/
theorem the_same_smooth_manifold_atlas_admits_a_countable_borel_chart_choice :
    ∀ (M : Type u) [TopologicalSpace M] [SecondCountableTopology M] [Nonempty M],
      let E := EuclideanSpace ℝ (Fin 4)
      ∀ (A : ChartedSpace E M),
        (letI := A; IsManifold 𝓘(ℝ,E) ∞ M) →
        ∃ (B : ChartedSpace E M) (_ : letI := B; IsManifold 𝓘(ℝ,E) ∞ M)
          (U : ℕ → Set M) (center : ℕ → M),
          B.atlas = A.atlas ∧
          (∀ i, @MeasurableSet M (borel M) (U i)) ∧
          (∀ q, ∃ i, q ∈ U i) ∧
          ∀ i q, q ∈ U i → B.chartAt q = B.chartAt (center i) := by
  classical
  intro M _ _ _ E A hA
  let sources : M → Set M := fun q => (A.chartAt q).source
  have hSourcesOpen (q : M) : IsOpen (sources q) := (A.chartAt q).open_source
  have hSourcesCover : (Set.univ : Set M) ⊆ ⋃ q, sources q := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, A.mem_chart_source q⟩
  obtain ⟨centers, hCountable, hCovers⟩ :=
    isLindelof_univ.elim_countable_subcover sources hSourcesOpen hSourcesCover
  obtain ⟨anchors, hAnchors⟩ := Set.countable_iff_exists_subset_range.mp hCountable
  let patches (i : ℕ) : Set M := sources (anchors i)
  have hCover (q : M) : ∃ i, q ∈ patches i := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hCovers (Set.mem_univ q))
    obtain ⟨haCenter, hqa⟩ := Set.mem_iUnion.mp ha
    obtain ⟨i, rfl⟩ := hAnchors haCenter
    exact ⟨i, hqa⟩
  let first := CountableBorelPatch.firstIndex patches hCover
  let U := CountableBorelPatch.cell patches
  have hFirst (q : M) : q ∈ U (first q) :=
    CountableBorelPatch.firstIndex_mem patches hCover q
  have hIndex (i : ℕ) (q : M) (hq : q ∈ U i) : first q = i := by
    change q ∈ CountableBorelPatch.cell patches i at hq
    rw [← CountableBorelPatch.firstIndex_fiber patches hCover i] at hq
    exact hq
  let B : ChartedSpace E M :=
    { atlas := A.atlas
      chartAt := fun q => A.chartAt (anchors (first q))
      mem_chart_source := fun q => CountableBorelPatch.cell_subset patches (first q) (hFirst q)
      chart_mem_atlas := fun q => A.chart_mem_atlas (anchors (first q)) }
  have hB : (letI := B; IsManifold 𝓘(ℝ,E) ∞ M) := by
    letI := B
    exact { compatible := fun he he' => hA.toHasGroupoid.compatible he he' }
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have hMeasurable (i : ℕ) : MeasurableSet (U i) :=
    CountableBorelPatch.cell_measurable patches
      (fun j => (hSourcesOpen (anchors j)).measurableSet) i
  have hCenter (i : ℕ) : ∃ q : M, (U i).Nonempty → q ∈ U i := by
    by_cases h : (U i).Nonempty
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨Classical.choice inferInstance, fun hc => (h hc).elim⟩
  choose center hcenter using hCenter
  refine ⟨B, hB, U, center, rfl, hMeasurable, fun q => ⟨first q, hFirst q⟩, ?_⟩
  intro i q hq
  have hc := hcenter i ⟨q, hq⟩
  change A.chartAt (anchors (first q)) = A.chartAt (anchors (first (center i)))
  rw [hIndex i q hq, hIndex i (center i) hc]

#print axioms the_same_smooth_manifold_atlas_admits_a_countable_borel_chart_choice

end KnotHolonomy.ProofExecution20261113.OriginalASDCountablePreferredManifoldChartsKeepTheSameAtlas
