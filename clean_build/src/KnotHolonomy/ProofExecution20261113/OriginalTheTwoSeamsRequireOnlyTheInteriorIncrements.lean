import KnotHolonomy.ProofExecution20261113.OriginalTheActualSeamIncrementSolutionsUseTheSameInteriorOverlap

noncomputable section
open Set Function Filter Manifold
open scoped Classical _root_.Topology Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsRequireOnlyTheInteriorIncrements

universe u v

private theorem difference_constant_on_overlap {X : Type u} [TopologicalSpace X]
    (A : Set X) (hc : IsConnected A)
    (F h : X → ℝ) (he : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) :
    ∃ c : ℝ, ∀ x ∈ A, h x = F x + c := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  let d : X → ℝ := fun x => h x - F x
  have hlocal : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, d y = d x := by
    intro x hx
    filter_upwards [he x hx] with y hy
    change h y - F y = h x - F x
    exact sub_eq_sub_iff_sub_eq_sub.mp hy
  let S : Set X := {x | d x = d x₀}
  have hcover : A ⊆ interior S ∪ interior Sᶜ := by
    intro x hx
    by_cases heq : d x = d x₀
    · left
      apply mem_interior_iff_mem_nhds.mpr
      exact (hlocal x hx).mono fun _ hy => hy.trans heq
    · right
      apply mem_interior_iff_mem_nhds.mpr
      exact (hlocal x hx).mono fun _ hy hmem => heq (hy.symm.trans hmem)
  have hdisj : Disjoint (interior S) (interior Sᶜ) := by
    exact Set.disjoint_left.mpr fun _ hu hv => (interior_subset hv) (interior_subset hu)
  have hbase : (A ∩ interior S).Nonempty :=
    ⟨x₀, hx₀, mem_interior_iff_mem_nhds.mpr (hlocal x₀ hx₀)⟩
  have hsub : A ⊆ interior S :=
    hc.isPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
      hdisj hcover hbase
  refine ⟨d x₀, ?_⟩
  intro x hx
  have hxS : x ∈ S := interior_subset (hsub hx)
  have heq : h x - F x = d x₀ := hxS
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

private theorem patch_many.{w}
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w}
    (O : ι → Set X) (p : ι → X → ℝ) (U : Set X) (V : κ → Set X) (D : Set X) :
    (∀ x ∈ D, ∃ i, x ∈ O i) →
    IsOpen U → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ D, x ∈ U ∨ ∃ k, x ∈ V k) →
    U ⊆ D → (∀ k, V k ⊆ D) →
    (∀ k, IsOpen (V k) ∧ IsConnected (U ∩ V k) ∧
      ∃ F : X → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    (∃ F : X → ℝ, ∀ i x, x ∈ U → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    ∃ F : X → ℝ, ∀ i x, x ∈ D → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  rintro hc hu hp hcov hUD _hVD hv ⟨f, hf⟩
  choose g hg using fun k => (hv k).2.2
  have hshift : ∀ k, ∃ c : ℝ, ∀ x ∈ U ∩ V k, f x = g k x + c := by
    intro k
    apply difference_constant_on_overlap (U ∩ V k) (hv k).2.1 (g k) f
    intro x hx
    obtain ⟨i, hi⟩ := hc x (hUD hx.1)
    filter_upwards [hf i x hx.1 hi, hg k i x hx.2 hi] with y hy hz
    exact hy.trans hz.symm
  choose c hcg using hshift
  let F : X → ℝ := fun x =>
    if h : ∃ k, x ∈ V k then g h.choose x + c h.choose else f x
  have hFU : ∀ x ∈ U, F x = f x := by
    intro x hx
    dsimp only [F]
    split
    · rename_i h
      exact (hcg h.choose x ⟨hx, h.choose_spec⟩).symm
    · rfl
  have hFV : ∀ k, ∀ x ∈ V k, F x = g k x + c k := by
    intro k x hx
    have h : ∃ j, x ∈ V j := ⟨k, hx⟩
    have heq : h.choose = k := by
      by_contra hn
      exact Set.disjoint_left.mp (hp hn) h.choose_spec hx
    dsimp only [F]
    rw [dite_eq_left h, heq]
  refine ⟨F, ?_⟩
  intro i x hx hi
  rcases hcov x hx with h | ⟨k, h⟩
  · filter_upwards [hu.mem_nhds h, hf i x h hi] with y hy he
    rw [hFU y hy, hFU x h]
    exact he
  · filter_upwards [(hv k).1.mem_nhds h, hg k i x h hi] with y hy he
    rw [hFV k y hy, hFV k x h, ← he]
    ring

theorem the_two_seams_require_only_the_interior_increments :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := Set.range (ambientInteriorMap d)
    ∀ {ι : Type u} (O : ι → Set (Completion.Ambient d))
      (p : ι → Completion.Ambient d → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∀ {κ : Type v} (W : Set (Completion.Ambient d)) (V : κ → Set (Completion.Ambient d)),
    IsOpen W → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) →
    W ⊆ U → (∀ k, V k ⊆ U) →
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k) ∧
      ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    (∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ W → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d U ι O p ho hc hd κ W V hw hp hcov hWU hVU hv hf
  have hinterior := patch_many O p W V U (fun x _ => hc x) hw hp hcov hWU hVU hv hf
  obtain ⟨hu, hp', hcov', hs⟩ :=
    OriginalTheActualSeamIncrementSolutionsUseTheSameInteriorOverlap.the_actual_seam_increment_solutions_use_the_same_interior_overlap
      d O p ho hc hd
  let seams : Bool → Set (Completion.Ambient d) := fun b =>
    Set.range (if b then Completion.outerSeam d else Completion.innerSeam d)
  obtain ⟨F, hF⟩ := patch_many O p U seams Set.univ (fun x _ => hc x) hu hp'
    (fun x _ => hcov' x) (Set.subset_univ _) (fun _ => Set.subset_univ _) hs hinterior
  exact ⟨F, fun i x hi => hF i x (Set.mem_univ x) hi⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := Set.range (ambientInteriorMap d)
    ∀ {ι : Type u} (O : ι → Set (Completion.Ambient d))
      (p : ι → Completion.Ambient d → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∀ {κ : Type v} (W : Set (Completion.Ambient d)) (V : κ → Set (Completion.Ambient d)),
    IsOpen W → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) →
    W ⊆ U → (∀ k, V k ⊆ U) →
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k) ∧
      ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    (∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ W → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := the_two_seams_require_only_the_interior_increments.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsRequireOnlyTheInteriorIncrements
