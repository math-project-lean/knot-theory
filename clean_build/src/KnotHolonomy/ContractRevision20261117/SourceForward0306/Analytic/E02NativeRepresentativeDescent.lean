import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02StageTensorBound
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
open NativeCompactTestStages NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable {R : NativeLinearTransport A F} (L : NativeAtlasLaws A)
include L in
theorem sameCore_of_nativeChartValues {i : A.Chart} {K : Set A.Model} (hU : K ⊆ A.domain i)
    (s t : NativeCompactCore.Core A F R)
    (hs : ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K → s.val j y = 0)
    (ht : ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K → t.val j y = 0)
    (he : ∀ x ∈ K, s.val i x = t.val i x) : s = t := by
  apply NativeCompactCore.ext_on
  intro j y hy
  by_cases h : A.projection j y ∈ A.projection i '' K
  · obtain ⟨x,hx,hxy⟩ := h
    obtain ⟨a,hsrc,htar,hxa,ha⟩ := L.lift_complete i j x y (hU hx) hy hxy
    subst i; subst j; subst y
    rw [s.property.2.1.2 a x hxa,t.property.2.1.2 a x hxa,he x hx]
  · rw [hs j y hy h,ht j y hy h]
include L in
theorem independent_chartInsertion {i j : A.Chart} {K T : Set A.Model} (hU : K ⊆ A.domain i)
    (s : nativeChartStage R i K) (t : nativeChartStage R j T) (hTK : A.projection j '' T ⊆ A.projection i '' K)
    (he : ∀ x ∈ K, s.val.val i x = t.val.val i x) : s.val = t.val :=
  sameCore_of_nativeChartValues L hU s.val t.val s.property.2 (fun l y hy hn => t.property.2 l y hy (fun h => hn (hTK h))) he
#print axioms independent_chartInsertion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
