import Mathlib.Analysis.Normed.Order.Lattice

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set Filter Topology

theorem collar_closed {M Y : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y]
    (e : Y × ℝ → M) (r : M → ℝ) (hr : Continuous r) (b : ℝ) (hb : b ≤ 0)
    (he : ContinuousOn e {p | b ≤ p.2})
    (hh : ∀ y t, b ≤ t → r (e (y, t)) = max 0 t) :
    IsClosed (e '' {p | b ≤ p.2}) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let L := r p + 1
  have hpL : r p < L := lt_add_of_pos_right _ zero_lt_one
  let C : Set (Y × ℝ) := univ ×ˢ Icc b L
  have hC : IsCompact C := isCompact_univ.prod isCompact_Icc
  have hCsub : C ⊆ {q | b ≤ q.2} := fun _ hq => hq.2.1
  have hImage : IsClosed (e '' C) := (hC.image_of_continuousOn (he.mono hCsub)).isClosed
  have hpImage : p ∉ e '' C := by
    rintro ⟨q, hq, rfl⟩
    exact hp ⟨q, hCsub hq, rfl⟩
  have hBound : {q : M | r q < L} ∈ 𝓝 p :=
    (isOpen_lt hr continuous_const).mem_nhds hpL
  filter_upwards [hBound, hImage.isOpen_compl.mem_nhds hpImage] with q hq hqImage
  rintro ⟨⟨y, t⟩, ht, rfl⟩
  have htL : t ≤ L := (le_max_right 0 t).trans <| by
    rw [← hh y t ht]
    exact (show r (e (y, t)) < L from hq).le
  exact hqImage ⟨(y, t), ⟨mem_univ y, ht, htL⟩, rfl⟩

theorem collar_compact {M Y : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y]
    (e : Y × ℝ → M) (r : M → ℝ) (hr : IsCompact {p | r p ≤ 0})
    (he : ContinuousOn e {p | 0 ≤ p.2})
    (hh : ∀ p, 0 < r p → ∃ y t, 0 ≤ t ∧ e (y, t) = p)
    (hm : ∀ y t, 0 ≤ t → r (e (y, t)) = t) (F : M → M) (hF : Continuous F)
    (h : ∀ y t, 0 ≤ t → F (e (y, t)) = F (e (y, 0))) :
    IsCompact (Set.range F) := by
  have hRange : Set.range F = F '' {p | r p ≤ 0} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : r p ≤ 0
      · exact ⟨p, hp, rfl⟩
      · obtain ⟨y, t, ht, rfl⟩ := hh p (lt_of_not_ge hp)
        exact ⟨e (y, 0), (hm y 0 le_rfl).le, (h y t ht).symm⟩
    · rintro ⟨p, _, rfl⟩
      exact ⟨p, rfl⟩
  rw [hRange]
  exact hr.image hF

#print axioms collar_closed
#print axioms collar_compact

end Knot036.Tail
