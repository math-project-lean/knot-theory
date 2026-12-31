import KnotHolonomy.ProofExecution20261113.OriginalOneDisjointFamilyFillsAllHolesForLocalIncrements

noncomputable section
open Set Function Filter
open scoped Classical _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalAContinuousExteriorPlacementKeepsExactlyTheChartIncrements

universe u v w z

theorem a_continuous_exterior_placement_keeps_exactly_the_chart_increments :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ {Y : Type z} [TopologicalSpace Y] (g : X → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : X → ℝ, ∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x) := by
  intro X _ _ ι κ B U V hB hs hU hUB hV hVB hdisj hcover hUV Y _ g hg O p ho hc hd
  let W : ι → Set X := fun i => U ∩ g ⁻¹' O i
  let f : ι → X → ℝ := fun i x => p i (g x)
  have hopen : ∀ i, IsOpen (W i) := fun i => hg.isOpen_inter_preimage hU (ho i)
  have hall : U ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact mem_iUnion.mpr ⟨i, show x ∈ U ∩ g ⁻¹' O i from ⟨hx, hi⟩⟩
  have hdiff : ∀ i j x, x ∈ U → x ∈ W i → x ∈ W j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x := by
    intro i j x hx hi hj
    change x ∈ U ∩ g ⁻¹' O i at hi
    change x ∈ U ∩ g ⁻¹' O j at hj
    have ht : Tendsto g (𝓝 x) (𝓝 (g x)) := hg.continuousAt (hU.mem_nhds hx)
    exact ht.eventually (hd i j (g x) hi.2 hj.2)
  obtain ⟨F, hF⟩ :=
    OriginalOneDisjointFamilyFillsAllHolesForLocalIncrements.one_disjoint_family_fills_all_holes_for_local_increments
      B U V hB hs hU hUB hV hVB hdisj hcover hUV W f hopen hall hdiff
  refine ⟨F, ?_⟩
  intro i x hx hi
  exact hF i x hx (show x ∈ U ∩ g ⁻¹' O i from ⟨hx, hi⟩)

private theorem checkedExpected :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ {Y : Type z} [TopologicalSpace Y] (g : X → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : X → ℝ, ∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x) := a_continuous_exterior_placement_keeps_exactly_the_chart_increments.{u,v,w,z}

end KnotHolonomy.ProofExecution20261113.OriginalAContinuousExteriorPlacementKeepsExactlyTheChartIncrements
