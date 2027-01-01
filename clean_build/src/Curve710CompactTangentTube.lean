import Curve708LengthComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Construct the compact tangent carrier from the actual curve, not from a
hypothetical chord family. Every sufficiently close tangent pair lies in it. -/
theorem curve_compact_tangent_tube (f v : ℝ → E) {A B : ℝ} {O : Set E}
    (ho : IsOpen O) (cf : ContinuousOn f (Icc A B)) (cv : ContinuousOn v (Icc A B))
    (hf : MapsTo f (Icc A B) O) :
    ∃ (C : Set (E×E)) (ρ : ℝ),IsCompact C ∧ C⊆O ×ˢ univ ∧ 0<ρ ∧
      (∀ t∈Icc A B,(f t,v t)∈C) ∧
      (∀ t∈Icc A B,∀ z : E×E,dist z (f t,v t)<ρ → z∈C) := by
  let K : Set (E×E) := (fun t=>(f t,v t)) '' Icc A B
  have hk : IsCompact K := isCompact_Icc.image_of_continuousOn (cf.prodMk cv)
  have sub : K⊆O ×ˢ univ := by
    rintro z ⟨t,ht,rfl⟩
    exact ⟨hf ht,mem_univ _⟩
  obtain ⟨ρ,hρ,hsub⟩ := hk.exists_cthickening_subset_open (ho.prod isOpen_univ) sub
  refine ⟨Metric.cthickening ρ K,ρ,hk.cthickening,hsub,hρ,?_,?_⟩
  · intro t ht
    exact Metric.mem_cthickening_of_dist_le _ _ ρ K ⟨t,ht,rfl⟩ (by simpa using hρ.le)
  · intro t ht z hz
    exact Metric.mem_cthickening_of_dist_le _ _ ρ K ⟨t,ht,rfl⟩ hz.le
#print axioms curve_compact_tangent_tube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
