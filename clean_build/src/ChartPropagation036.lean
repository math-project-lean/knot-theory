import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

open Set Filter Topology

namespace Knot036.Chart

theorem propagate_sign {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (U : ι → Set X) (s : ι → X → Prop) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hs : ∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, s i y ↔ s i x)
    (he : ∀ i j, ∀ x ∈ U i, x ∈ U j → (s i x ↔ s j x))
    (x₀ : X) (i₀ : ι) (hi : x₀ ∈ U i₀) (hx : s i₀ x₀) :
    ∀ i, ∀ x ∈ U i, s i x := by
  let S : Set X := {x | ∃ i, x ∈ U i ∧ s i x}
  have hRead (i : ι) (x : X) (hxi : x ∈ U i) : x ∈ S ↔ s i x := by
    constructor
    · rintro ⟨j,hxj,hj⟩
      exact (he j i x hxj hxi).mp hj
    · intro hf
      exact ⟨i,hxi,hf⟩
  have hLocal (x : X) : ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S := by
    obtain ⟨i,hxi⟩ := hc x
    filter_upwards [(hU i).eventually_mem hxi, hs i x hxi] with y hy hyx
    exact (hRead i y hy).trans (hyx.trans (hRead i x hxi).symm)
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hxS =>
    (hLocal x).mono fun y hy => hy.mpr hxS
  have hOpenCompl : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hxS =>
    (hLocal x).mono fun y hy hyS => hxS (hy.mp hyS)
  have hClopen : IsClopen S := ⟨isOpen_compl_iff.mp hOpenCompl, hOpen⟩
  have hSeed : x₀ ∈ S := ⟨i₀,hi,hx⟩
  have hAll : S = univ := (isClopen_iff.mp hClopen).resolve_left fun h => by
    simpa [h] using hSeed
  intro i x hxi
  exact (hRead i x hxi).mp (hAll.symm ▸ mem_univ x)

theorem seed_preconnected {X : Type*} [TopologicalSpace X] (x₀ : X)
    (h : ∀ x : X, x₀ ∈ connectedComponent x) : PreconnectedSpace X := by
  apply preconnectedSpace_iff_connectedComponent.mpr
  intro x
  rw [connectedComponent_eq (h x)]
  apply Set.eq_univ_of_forall
  intro y
  rw [← connectedComponent_eq (h y)]
  exact mem_connectedComponent

#print axioms propagate_sign
#print axioms seed_preconnected

end Knot036.Chart
