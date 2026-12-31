import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Order.SetNotation

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

open Set

universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304CompactUniformInjectivity

theorem compact_uniform_injective_neighborhood
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (K : Set X) (hK : IsCompact K)
    (hKinj : Set.InjOn f K)
    (hloc : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.InjOn f U := by
  classical
  let A := {U : Set X // IsOpen U ∧ Set.InjOn f U}
  let W : Set (X × X) :=
    {p : X × X | f p.1 ≠ f p.2} ∪ ⋃ U : A, (U.val ×ˢ U.val)
  have hne : IsOpen {p : X × X | f p.1 ≠ f p.2} :=
    isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)
  have hW : IsOpen W := by
    change IsOpen ({p : X × X | f p.1 ≠ f p.2} ∪ ⋃ U : A, (U.val ×ˢ U.val))
    exact hne.union (isOpen_iUnion fun U : A => U.property.1.prod U.property.1)
  have hKW : K ×ˢ K ⊆ W := by
    intro p hp
    change f p.1 ≠ f p.2 ∨ p ∈ ⋃ U : A, (U.val ×ˢ U.val)
    by_cases he : f p.1 = f p.2
    · have hxy : p.1 = p.2 := hKinj hp.1 hp.2 he
      obtain ⟨U, hU, hpU, hUi⟩ := hloc p.1 hp.1
      refine Or.inr (Set.mem_iUnion.mpr ?_)
      refine ⟨⟨U, hU, hUi⟩, ?_⟩
      exact ⟨hpU, hxy ▸ hpU⟩
    · exact Or.inl he
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    generalized_tube_lemma hK hK hW hKW
  refine ⟨U ∩ V, hU.inter hV, ?_, ?_⟩
  · intro x hx
    exact ⟨hKU hx, hKV hx⟩
  · intro x hx y hy hxy
    have hpW : (x, y) ∈ W := hUV ⟨hx.1, hy.2⟩
    change f x ≠ f y ∨ (x, y) ∈ ⋃ L : A, (L.val ×ˢ L.val) at hpW
    rcases hpW with hne | hlocal
    · exact (hne hxy).elim
    · obtain ⟨L, hL⟩ := Set.mem_iUnion.mp hlocal
      exact L.property.2 hL.1 hL.2 hxy

end KnotHolonomy.ProofExecution20261021.Task0304CompactUniformInjectivity
