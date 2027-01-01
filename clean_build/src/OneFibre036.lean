import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set Filter Function Topology

theorem one_fibre {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    (f : X → Y) (hf : Continuous f) (hs : Surjective f)
    (ho : ∀ x y, f x = f y → ∃ g : X → X, Continuous g ∧ g x = y ∧ ∀ z, f (g z) = f z)
    (hx : ∃ p : X, ∀ q, f p = f q → p = q) : ConnectedSpace X := by
  classical
  obtain ⟨p, hUnique⟩ := hx
  have hImageClopen (S : Set X) (hS : IsClopen S) : IsClopen (f '' S) := by
    let Q := f ⁻¹' (f '' S)
    have hQ : IsOpen Q := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hxQ
      obtain ⟨y, hy, hEq⟩ := hxQ
      obtain ⟨g, hg, hAt, hPreserves⟩ := ho x y hEq.symm
      have hPre : x ∈ g ⁻¹' S := by
        change g x ∈ S
        rwa [hAt]
      exact Filter.mem_of_superset ((hS.2.preimage hg).mem_nhds hPre)
        (fun z hz => ⟨g z, hz, hPreserves z⟩)
    have hCompl : (f '' S)ᶜ = f '' Qᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hs y
        exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hxQ, rfl⟩
        exact hxQ
    have hClosed : IsClosed (f '' S)ᶜ := by
      rw [hCompl]
      exact (hQ.isClosed_compl.isCompact.image hf).isClosed
    exact ⟨(hS.1.isCompact.image hf).isClosed,
      by simpa only [compl_compl] using hClosed.isOpen_compl⟩
  have hTrivial (S : Set X) (hS : IsClopen S) : S = ∅ ∨ S = univ := by
    by_cases hNonempty : S.Nonempty
    · by_cases hComplNonempty : Sᶜ.Nonempty
      · have hFull : f '' S = univ := (hImageClopen S hS).eq_univ (hNonempty.image f)
        have hComplFull : f '' Sᶜ = univ :=
          (hImageClopen Sᶜ hS.compl).eq_univ (hComplNonempty.image f)
        have hMem : f p ∈ f '' S := hFull.symm ▸ mem_univ _
        have hMemCompl : f p ∈ f '' Sᶜ := hComplFull.symm ▸ mem_univ _
        obtain ⟨x, hxS, hxEq⟩ := hMem
        obtain ⟨y, hyS, hyEq⟩ := hMemCompl
        have hxy : x = y := (hUnique x hxEq.symm).symm.trans (hUnique y hyEq.symm)
        exact False.elim (hyS (hxy ▸ hxS))
      · right
        apply Set.eq_univ_of_forall
        intro x
        by_contra hNot
        exact hComplNonempty ⟨x, hNot⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hNonempty)
  have hPreconnected : IsPreconnected (univ : Set X) := by
    intro U V hU hV hCover hNU hNV
    by_contra hEmpty
    have hDisjoint (x : X) (hxU : x ∈ U) (hxV : x ∈ V) : False :=
      hEmpty ⟨x, mem_univ x, hxU, hxV⟩
    have hEq : Uᶜ = V := by
      ext x
      constructor
      · intro hxU
        exact (hCover (mem_univ x)).resolve_left hxU
      · intro hxV hxU
        exact hDisjoint x hxU hxV
    have hUClosed : IsClosed U := isOpen_compl_iff.mp (hEq.symm ▸ hV)
    rcases hTrivial U ⟨hUClosed, hU⟩ with hEmptyU | hAllU
    · obtain ⟨x, _, hxU⟩ := hNU
      simpa [hEmptyU] using hxU
    · obtain ⟨x, _, hxV⟩ := hNV
      exact hDisjoint x (hAllU.symm ▸ mem_univ x) hxV
  exact { toPreconnectedSpace := ⟨hPreconnected⟩, toNonempty := ⟨p⟩ }

#print axioms one_fibre

end Knot036.Tail
