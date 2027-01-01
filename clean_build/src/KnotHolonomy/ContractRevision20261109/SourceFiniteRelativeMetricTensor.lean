import KnotHolonomy.ContractRevision20261109.SourceSmoothChartMetric
import KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricPartition
import KnotHolonomy.ContractRevision20261109.SourceWeightedMetricQuadratic

/-! The actual finite weighted tensor used for relative extension.
All positivity and smoothness are supplied from the chosen local fields;
no global background metric is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricTensor
open SourceSmoothChartMetric SourceFiniteRelativeMetricPartition SourceWeightedMetricQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

def relativeLocalTensor
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) :
    Option M → ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ
  | none => A
  | some p => smoothChartTensor I p

def finiteRelativeTensor
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (t : Finset (Option M)) (ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ)
    (z : M) : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
  ∑ i : {i : Option M // i ∈ t}, (ρ i z) • relativeLocalTensor I A i.val z

theorem finiteRelativeTensor_apply
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (t : Finset (Option M)) (ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ)
    (z : M) (u v : TangentSpace I z) :
    finiteRelativeTensor I A t ρ z u v =
      ∑ i : {i : Option M // i ∈ t}, ρ i z * relativeLocalTensor I A i.val z u v := by
  simp only [finiteRelativeTensor,sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem relativeLocalTensor_positive
    (B : Set M) (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ∀ z ∈ U, ∀ u : TangentSpace I z, u ≠ 0 → 0 < A z u u)
    (i : Option M) (z : M) (hz : z ∈ relativeMetricCover (H := H) B U i)
    (u : TangentSpace I z) (hu : u ≠ 0) : 0 < relativeLocalTensor I A i z u u := by
  cases i with
  | none => exact hA z hz u hu
  | some p => exact smoothChartTensor_positive I p z hz.1 u hu

theorem finiteRelativeTensor_positive
    (B : Set M) (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ∀ z ∈ U, ∀ u : TangentSpace I z, u ≠ 0 → 0 < A z u u)
    (t : Finset (Option M)) (ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ)
    (hρ : ρ.IsSubordinate (fun i => relativeMetricCover (H := H) B U i.val))
    (z : M) (u : TangentSpace I z) (hu : u ≠ 0) :
    0 < finiteRelativeTensor I A t ρ z u u := by
  rw [finiteRelativeTensor_apply]
  have hpos : ∀ i : {i : Option M // i ∈ t}, 0 < ρ i z →
      0 < ρ i z * relativeLocalTensor I A i.val z u u := by
    intro i hi
    have hz := hρ i (subset_closure (mem_support.mpr hi.ne'))
    exact mul_pos hi (relativeLocalTensor_positive I B U A hA i.val z hz u hu)
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : ρ i z = 0
    · simp only [hi,zero_mul,le_refl]
    · exact (hpos i (lt_of_le_of_ne (ρ.nonneg i z) (Ne.symm hi))).le
  · obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ z)
    exact ⟨i,Finset.mem_univ _,hpos i hi⟩

theorem finiteRelativeTensor_symmetric
    (B : Set M) (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ∀ z ∈ U, ∀ u v : TangentSpace I z, A z u v = A z v u)
    (t : Finset (Option M)) (ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ)
    (hρ : ρ.IsSubordinate (fun i => relativeMetricCover (H := H) B U i.val))
    (z : M) (u v : TangentSpace I z) :
    finiteRelativeTensor I A t ρ z u v = finiteRelativeTensor I A t ρ z v u := by
  rw [finiteRelativeTensor_apply,finiteRelativeTensor_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ρ i z = 0
  · simp only [hi,zero_mul]
  · have hz := hρ i (subset_closure (mem_support.mpr hi))
    apply congrArg (fun r : ℝ => ρ i z * r)
    rcases i with ⟨i,hit⟩
    cases i with
    | none => exact hA z hz u v
    | some p => exact smoothChartTensor_symmetric I p z u v

theorem relativeLocalTensor_quadratic_smooth
    (B : Set M) (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => A z.proj z.2 z.2) {z | z.proj ∈ U})
    (i : Option M) :
    ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => relativeLocalTensor I A i z.proj z.2 z.2)
      {z | z.proj ∈ relativeMetricCover (H := H) B U i} := by
  cases i with
  | none => exact hA
  | some p => exact (smoothChartTensor_quadratic_smooth I p).mono (fun _ h => h.1)

theorem finiteRelativeTensor_quadratic_smooth
    (B : Set M) (hB : IsClosed B) (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => A z.proj z.2 z.2) {z | z.proj ∈ U})
    (t : Finset (Option M)) (ρ : SmoothPartitionOfUnity {i : Option M // i ∈ t} I M univ)
    (hρ : ρ.IsSubordinate (fun i => relativeMetricCover (H := H) B U i.val)) :
    ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => finiteRelativeTensor I A t ρ z.proj z.2 z.2) := by
  classical
  have hterm : ∀ i : {i : Option M // i ∈ t}, ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => ρ i z.proj * relativeLocalTensor I A i.val z.proj z.2 z.2) := by
    intro i
    exact weighted_metric_quadratic_smooth I
      ⟨relativeMetricCover (H := H) B U i.val,relativeMetricCover_open B hB U i.val⟩
      (relativeLocalTensor I A i.val) (relativeLocalTensor_quadratic_smooth I B U A hA i.val)
      (ρ i) (ρ i).contMDiff (hρ i)
  have hsum : ∀ s : Finset {i : Option M // i ∈ t}, ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M =>
        ∑ i ∈ s, ρ i z.proj * relativeLocalTensor I A i.val z.proj z.2 z.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contMDiff_const (c := (0 : ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact contDiff_add.comp_contMDiff ((hterm i).prodMk_space ih)
  apply (hsum Finset.univ).congr
  intro z
  exact finiteRelativeTensor_apply I A t ρ z.proj z.2 z.2

#print axioms finiteRelativeTensor_positive
#print axioms finiteRelativeTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceFiniteRelativeMetricTensor
