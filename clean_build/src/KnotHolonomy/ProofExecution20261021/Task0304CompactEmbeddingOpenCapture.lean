import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261021.Task0304CompactEmbeddingOpenCapture

open Set

/-- A compact embedded source has no points outside an open source neighborhood
over a sufficiently small open neighborhood of the specified seam. -/
theorem compact_embedding_open_source_capture
    {X Y D Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace D]
    (i : X → Y) (hi : Continuous i) (hinj : Function.Injective i)
    (J : D → Y) (hJ : Continuous J) (s : Z → D) (b : Z → X)
    (W : Set X) (hW : IsOpen W) (hb : ∀ z, b z ∈ W)
    (hseam : ∀ z, J (s z) = i (b z))
    (V : Set D) (hV : IsOpen V) (hs : ∀ z, s z ∈ V) :
    ∃ Vg : Set D, IsOpen Vg ∧ Vg ⊆ V ∧ (∀ z, s z ∈ Vg) ∧
      ∀ a ∈ Vg, ∀ x, J a = i x → x ∈ W := by
  classical
  let K : Set Y := i '' Wᶜ
  have hKcompact : IsCompact K := (hW.isClosed_compl.isCompact).image hi
  have hKclosed : IsClosed K := hKcompact.isClosed
  let O : Set Y := Kᶜ
  have hO : IsOpen O := hKclosed.isOpen_compl
  have hbO (z : Z) : i (b z) ∈ O := by
    change i (b z) ∉ i '' Wᶜ
    rintro ⟨x, hx, hxb⟩
    apply hx
    rw [hinj hxb]
    exact hb z
  let Vg : Set D := V ∩ J ⁻¹' O
  refine ⟨Vg, hV.inter (hO.preimage hJ), ?_, ?_, ?_⟩
  · intro a ha
    exact ha.1
  · intro z
    refine ⟨hs z, ?_⟩
    change J (s z) ∈ O
    rw [hseam z]
    exact hbO z
  · intro a ha x hax
    by_contra hx
    have havoid : J a ∉ i '' Wᶜ := ha.2
    exact havoid ⟨x, hx, hax.symm⟩

end KnotHolonomy.ProofExecution20261021.Task0304CompactEmbeddingOpenCapture
