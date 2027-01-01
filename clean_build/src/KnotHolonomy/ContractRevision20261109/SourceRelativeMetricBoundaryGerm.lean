import KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricTensor

/-! Relative metric extension with an actual common open neighbourhood
of the prescribed closed set. The chart weights vanish there, so the
given metric is retained exactly, not merely up to a homotopy. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceRelativeMetricBoundaryGerm
open SourceFiniteRelativeMetricPartition SourceFiniteRelativeMetricTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

theorem finiteRelativeTensor_near_boundary
    (B : Set M) (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (t : Finset (Option M)) (ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ)
    (hρ : ρ.IsSubordinate (fun i => relativeMetricCover (H := H) B U i.val))
    (p : M) (hp : p ∈ B) :
    ∀ᶠ z in 𝓝 p, finiteRelativeTensor I A t ρ z = A z := by
  classical
  have he : ∀ i : {i : Option M // i ∈ t}, ∀ᶠ z in 𝓝 p,
      (ρ i z) • relativeLocalTensor I A i.val z = (ρ i z) • A z := by
    rintro ⟨i,hit⟩
    cases i with
    | none => exact Filter.Eventually.of_forall (fun _ => rfl)
    | some q =>
      have hn : p ∉ tsupport (ρ ⟨some q,hit⟩) := fun h => (hρ ⟨some q,hit⟩ h).2 hp
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
      change ρ ⟨some q,hit⟩ z = 0 at hz
      rw [hz]
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      change (0 : ℝ) * relativeLocalTensor I A (some q) z u v = (0 : ℝ) * A z u v
      simp only [zero_mul]
  filter_upwards [Filter.eventually_all.mpr he] with z hz
  have hsum : ∑ i : {i : Option M // i ∈ t}, ρ i z = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ z)
  calc
    finiteRelativeTensor I A t ρ z =
        ∑ i : {i : Option M // i ∈ t}, (ρ i z) • A z :=
      Finset.sum_congr rfl (fun i _ => hz i)
    _ = (∑ i : {i : Option M // i ∈ t}, ρ i z) • A z := (Finset.sum_smul).symm
    _ = A z := by rw [hsum,one_smul]

theorem exists_relative_global_metric
    (B : Set M) (hB : IsClosed B) (U : TopologicalSpace.Opens M) (hBU : B ⊆ U)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hSymm : ∀ z ∈ U, ∀ u v : TangentSpace I z, A z u v = A z v u)
    (hPos : ∀ z ∈ U, ∀ u : TangentSpace I z, u ≠ 0 → 0 < A z u u)
    (hSmooth : ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => A z.proj z.2 z.2) {z | z.proj ∈ U}) :
    ∃ g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ,
      (∀ z, ∀ u v : TangentSpace I z, g z u v = g z v u) ∧
      (∀ z, ∀ u : TangentSpace I z, u ≠ 0 → 0 < g z u u) ∧
      ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle I M => g z.proj z.2 z.2) ∧
      ∃ V : TopologicalSpace.Opens M, B ⊆ V ∧ (V : Set M) ⊆ U ∧
        ∀ z ∈ V, g z = A z := by
  obtain ⟨t,ρ,hρ⟩ := exists_finite_relative_metric_partition I B hB U hBU
  let g := finiteRelativeTensor I A t ρ
  let V : TopologicalSpace.Opens M :=
    ⟨interior {z : M | z ∈ U ∧ g z = A z},isOpen_interior⟩
  refine ⟨g,finiteRelativeTensor_symmetric I B U A hSymm t ρ hρ,
    finiteRelativeTensor_positive I B U A hPos t ρ hρ,
    finiteRelativeTensor_quadratic_smooth I B hB U A hSmooth t ρ hρ,V,?_,?_,?_⟩
  · intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [U.isOpen.mem_nhds (hBU hz),
      finiteRelativeTensor_near_boundary I B U A t ρ hρ z hz] with w hw he
    exact ⟨hw,he⟩
  · intro z hz
    exact (interior_subset hz).1
  · intro z hz
    exact (interior_subset hz).2

#print axioms exists_relative_global_metric
end KnotHolonomy.ContractRevision20261109.SourceRelativeMetricBoundaryGerm
