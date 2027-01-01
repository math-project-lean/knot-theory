import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02GenericSignedCollarPullback
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02

private def finiteMetricEuclideanEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_euclideanSpace])

/-- Transport the Euclidean form to the given model without changing its norm,
its topology, or the supplied atlas. -/
def finiteMetricSeed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let e := (finiteMetricEuclideanEquiv E).toContinuousLinearMap
  (innerSL ℝ (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).bilinearComp e e

theorem finiteMetricSeed_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u v : E) : finiteMetricSeed E u v = finiteMetricSeed E v u := by
  simp [finiteMetricSeed,ContinuousLinearMap.bilinearComp_apply,real_inner_comm]

theorem finiteMetricSeed_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) (hv : v ≠ 0) : 0 < finiteMetricSeed E v v := by
  have h : finiteMetricEuclideanEquiv E v ≠ 0 := by
    intro hz
    exact hv ((finiteMetricEuclideanEquiv E).injective (hz.trans (map_zero _).symm))
  simpa [finiteMetricSeed,ContinuousLinearMap.bilinearComp_apply] using (real_inner_self_pos.mpr h)

/-- The partition is constructed for the specified compact atlas, not supplied as a metric input. -/
theorem exists_generic_finite_chart_partition
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] :
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t I M univ),
      w.IsSubordinate (fun i : t => (chartAt H i.val).source) := by
  classical
  have hcov : (univ : Set M) ⊆ ⋃ a : M, (chartAt H a).source := fun p _ =>
    mem_iUnion.mpr ⟨p,mem_chart_source H p⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun a : M => (chartAt H a).open_source) hcov
  refine ⟨t,?_⟩
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ (fun i : t => (chartAt H i.val).source) (fun i => (chartAt H i.val).open_source)
  intro p hp
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨ha,hp⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,ha⟩,hp⟩


/-- A finite partition on the specified smooth carrier produces a symmetric,
positive and chart-smooth tensor. No orientation choice, metric, or external
carrier instance is needed to construct it. -/
theorem exists_genericFiniteChartMetric {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] :
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t I M univ),
      w.IsSubordinate (fun i : t => (chartAt H i.val).source) ∧
      let g := finiteSeedTensor I (finiteMetricSeed E) w
      ChartSmoothTensorOn I g univ ∧
      (∀ q u v, g q u v = g q v u) ∧
      ∀ q v, v ≠ 0 → 0 < g q v v := by
  obtain ⟨t,w,hw⟩ := exists_generic_finite_chart_partition I (M := M)
  let g := finiteSeedTensor I (finiteMetricSeed E) w
  refine ⟨t,w,hw,?_,finiteSeedTensor_symm I _ _ finiteMetricSeed_symm,
    finiteSeedTensor_pos I _ _ finiteMetricSeed_pos hw⟩
  intro a
  rw [inter_univ]
  change ContMDiffOn I 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun q => chartTensorRepr I g a q) _
  unfold chartTensorRepr
  exact finiteSeedTensor_chart_smooth I _ _ hw a

#print axioms finiteMetricSeed_pos
#print axioms exists_genericFiniteChartMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
