import Mathlib.Topology.Separation.Hausdorff

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set
open Filter
open Topology

namespace Knot036.Forms

private theorem open_disagreement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {U : Set X} (hu : IsOpen U) {f g : X → Y}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    IsOpen {x : X | x ∈ U ∧ f x ≠ g x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hU := hu.mem_nhds hx.1
  have hp : ContinuousAt (fun y => (f y, g y)) x :=
    (hf.continuousAt hU).prodMk (hg.continuousAt hU)
  have hd : (diagonal Y)ᶜ ∈ 𝓝 (f x, g x) :=
    isClosed_diagonal.isOpen_compl.mem_nhds hx.2
  have hNe : ∀ᶠ y in 𝓝 x, f y ≠ g y := hp.tendsto.eventually hd
  exact (hu.eventually_mem hx.1).and hNe

theorem common_germ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {ι : Type*} [Fintype ι] (U : Set X) (hu : IsOpen U) (hn : U.Nonempty)
    (f : ι → X → Y) (g : X → Y) (hf : ∀ i, ContinuousOn (f i) U) (hg : ContinuousOn g U)
    (h : ∀ x ∈ U, ∃ i, f i x = g x) :
    ∃ x ∈ U, ∃ i, f i =ᶠ[𝓝 x] g := by
  classical
  have aux (s : Finset ι) :
      ∀ (W : Set X), IsOpen W → W.Nonempty → (∀ i, ContinuousOn (f i) W) →
        ContinuousOn g W → (∀ y ∈ W, ∃ i ∈ s, f i y = g y) →
          ∃ y ∈ W, ∃ i ∈ s, f i =ᶠ[𝓝 y] g := by
    induction s using Finset.induction_on with
    | empty =>
      intro W hW hne _ _ hcover
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi, _⟩ := hcover x hx
      exact (Finset.notMem_empty i hi).elim
    | @insert i s _ ih =>
      intro W hW hne hfW hgW hcover
      by_cases heq : EqOn (f i) g W
      · obtain ⟨x, hx⟩ := hne
        refine ⟨x, hx, i, Finset.mem_insert_self i s, ?_⟩
        exact (hW.eventually_mem hx).mono (fun _ hy => heq hy)
      · let V : Set X := {y | y ∈ W ∧ f i y ≠ g y}
        have hV : IsOpen V := open_disagreement hW (hfW i) hgW
        have hVne : V.Nonempty := by
          by_contra hempty
          apply heq
          intro y hy
          by_contra hn
          exact hempty ⟨y, ⟨hy, hn⟩⟩
        have hsub : V ⊆ W := fun _ hy => hy.1
        have hVcover : ∀ y ∈ V, ∃ k ∈ s, f k y = g y := by
          intro y hy
          obtain ⟨k, hk, hkg⟩ := hcover y (hsub hy)
          have hki : k ≠ i := by
            intro hki
            subst k
            exact hy.2 hkg
          exact ⟨k, (Finset.mem_insert.mp hk).resolve_left hki, hkg⟩
        obtain ⟨x, hx, k, hk, hkg⟩ := ih V hV hVne (fun k => (hfW k).mono hsub)
          (hgW.mono hsub) hVcover
        exact ⟨x, hsub hx, k, Finset.mem_insert_of_mem hk, hkg⟩
  have hcover : ∀ y ∈ U, ∃ i ∈ (Finset.univ : Finset ι), f i y = g y := by
    intro y hy
    obtain ⟨i, hi⟩ := h y hy
    exact ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨x, hx, i, _, hi⟩ := aux Finset.univ U hu hn hf hg hcover
  exact ⟨x, hx, i, hi⟩

theorem on_dense_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (U : Set X) (hu : IsOpen U) (f g : X → Y) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ V, IsOpen V → V.Nonempty → V ⊆ U → ∃ x ∈ V, f x = g x) : EqOn f g U := by
  intro x hx
  by_contra hne
  let V : Set X := {y | y ∈ U ∧ f y ≠ g y}
  obtain ⟨y, hy, heq⟩ := h V (open_disagreement hu hf hg) ⟨x, ⟨hx, hne⟩⟩ (fun _ hy => hy.1)
  exact hy.2 heq

#print axioms common_germ
#print axioms on_dense_eq

end Knot036.Forms
