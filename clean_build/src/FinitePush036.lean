import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set Filter Function Topology Manifold
open scoped ContDiff Topology Manifold

local notation "hc" => modelWithCornersEuclideanHalfSpace 4

theorem finite_push {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [CompactSpace M]
    (U K : Set M) (hu : IsOpen U)
    (h : ∀ p ∉ U, ∃ f : M → M,
      ContMDiff hc hc ∞ f ∧ f p ∈ U ∧
        (∀ q, f q = q ∨ f q ∈ U) ∧ (∀ q ∈ K, f =ᶠ[𝓝 q] id)) :
    ∃ F : M → M, ContMDiff hc hc ∞ F ∧ (∀ q, F q ∈ U) ∧
      ∀ q ∈ K, F =ᶠ[𝓝 q] id := by
  classical
  have hLocal (p : (Uᶜ : Set M)) :
      ∃ f : M → M, ContMDiff hc hc ∞ f ∧ f p ∈ U ∧
        (∀ q, f q = q ∨ f q ∈ U) ∧ (∀ q ∈ K, f =ᶠ[𝓝 q] id) :=
    h p.1 p.2
  choose f hf hfU hMove hNear using hLocal
  let V (p : (Uᶜ : Set M)) : Set M := f p ⁻¹' U
  have hVo (p : (Uᶜ : Set M)) : IsOpen (V p) := hu.preimage (hf p).continuous
  have hCover : (Uᶜ : Set M) ⊆ ⋃ p, V p :=
    fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hfU ⟨p, hp⟩⟩
  obtain ⟨J, hJ⟩ := hu.isClosed_compl.isCompact.elim_finite_subcover V hVo hCover
  have hCompose (s : Finset (Uᶜ : Set M)) :
      ∃ F : M → M, ContMDiff hc hc ∞ F ∧
        (∀ q, (q ∈ U ∨ ∃ p ∈ s, f p q ∈ U) → F q ∈ U) ∧
        (∀ q ∈ K, F =ᶠ[𝓝 q] id) := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨id, contMDiff_id, ?_, fun _ _ => Filter.Eventually.of_forall (fun _ => rfl)⟩
        rintro q (hq | ⟨p, hp, _⟩)
        · exact hq
        · exact (Finset.notMem_empty p hp).elim
    | @insert p s _ ih =>
        obtain ⟨F, hF, hFU, hFK⟩ := ih
        refine ⟨F ∘ f p, hF.comp (hf p), ?_, ?_⟩
        · intro q hq
          change F (f p q) ∈ U
          by_cases hqf : f p q ∈ U
          · exact hFU _ (Or.inl hqf)
          · rw [(hMove p q).resolve_right hqf]
            apply hFU
            rcases hq with hq | ⟨r, hr, hrU⟩
            · exact Or.inl hq
            · rcases Finset.mem_insert.mp hr with rfl | hrs
              · exact (hqf hrU).elim
              · exact Or.inr ⟨r, hrs, hrU⟩
        · intro q hq
          filter_upwards [hFK q hq, hNear p q hq] with x hFx hfx
          change F (f p x) = x
          change f p x = x at hfx
          rwa [hfx]
  obtain ⟨F, hF, hFU, hFK⟩ := hCompose J
  refine ⟨F, hF, fun q => hFU q ?_, hFK⟩
  by_cases hq : q ∈ U
  · exact Or.inl hq
  · obtain ⟨p, hp⟩ := mem_iUnion.mp (hJ hq)
    obtain ⟨hpJ, hqV⟩ := mem_iUnion.mp hp
    exact Or.inr ⟨p, hpJ, hqV⟩

#print axioms finite_push

end Knot036.Tail
end
