import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02GlobalNativeConnector
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
theorem compact_base_projected_shrink {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace P] [T2Space P]
    {K : Set X} (hc : IsCompact K) (f : X → Y) (π : Y → P) (ik : InjOn (π ∘ f) K)
    (cont : ∀ x ∈ K, ContinuousAt (π ∘ f) x) (localinj : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ InjOn f V := by
  let bad : Set (X × X) := {a | f a.1 = f a.2 ∧ a.1 ≠ a.2}
  have avoid : K ×ˢ K ⊆ (closure bad)ᶜ := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩ h
    by_cases e : a = b
    · subst b
      obtain ⟨U,hu,iu⟩ := localinj a ha
      obtain ⟨⟨s,t⟩,hst,hbad⟩ := (mem_closure_iff_nhds.mp h) (U ×ˢ U) (prod_mem_nhds hu hu)
      exact hbad.2 (iu hst.1 hst.2 hbad.1)
    · have ne : (π ∘ f) a ≠ (π ∘ f) b := fun eq => e (ik ha hb eq)
      obtain ⟨U,V,u,v,au,bv,dis⟩ := t2_separation ne
      have hU := (cont a ha).preimage_mem_nhds (u.mem_nhds au)
      have hV := (cont b hb).preimage_mem_nhds (v.mem_nhds bv)
      obtain ⟨⟨s,t⟩,hst,hbad⟩ := (mem_closure_iff_nhds.mp h) (((π ∘ f) ⁻¹' U) ×ˢ ((π ∘ f) ⁻¹' V)) (prod_mem_nhds hU hV)
      exact Set.disjoint_left.mp dis hst.1 ((show (π ∘ f) t = (π ∘ f) s from congrArg π hbad.1.symm) ▸ hst.2)
  obtain ⟨U,V,ou,ov,ku,kv,uv⟩ := generalized_tube_lemma hc hc isClosed_closure.isOpen_compl avoid
  refine ⟨U ∩ V,ou.inter ov,subset_inter ku kv,?_⟩
  intro a ha b hb eq
  by_contra ne
  exact uv (show (a,b) ∈ U ×ˢ V from ⟨ha.1,hb.2⟩) (subset_closure (show (a,b) ∈ bad from ⟨eq,ne⟩))
#print axioms compact_base_projected_shrink
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
