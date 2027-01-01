import PD071056SupportExcisionV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

/-- Finite support decomposition uses normality of the compact subspace,
not a false assumption that an arbitrary Hausdorff ambient space is normal. -/
theorem compact_support_open_split {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {C U V : Set Y} (hC : IsCompact C) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : C ⊆ U ∪ V) :
    ∃ K L : Set Y, IsCompact K ∧ IsCompact L ∧ K ⊆ U ∧ L ⊆ V ∧ K ∪ L = C := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let A : Set C := (Subtype.val ⁻¹' U)ᶜ
  let B : Set C := (Subtype.val ⁻¹' V)ᶜ
  have hA : IsClosed A := (hU.preimage continuous_subtype_val).isClosed_compl
  have hB : IsClosed B := (hV.preimage continuous_subtype_val).isClosed_compl
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z ha hb
    rcases hcover z.property with hu | hv
    · exact ha hu
    · exact hb hv
  obtain ⟨s,t,hs,ht,asub,bsub,dst⟩ := normal_separation hA hB dis
  refine ⟨Subtype.val '' sᶜ, Subtype.val '' tᶜ,
    hs.isClosed_compl.isCompact.image continuous_subtype_val,
    ht.isClosed_compl.isCompact.image continuous_subtype_val, ?_, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    by_contra h
    exact hz (asub h)
  · rintro _ ⟨z,hz,rfl⟩
    by_contra h
    exact hz (bsub h)
  · ext y
    constructor
    · rintro (⟨z,_,rfl⟩ | ⟨z,_,rfl⟩) <;> exact z.property
    · intro hy
      let z : C := ⟨y,hy⟩
      by_cases hz : z ∈ s
      · exact Or.inr ⟨z,fun ht' => Set.disjoint_left.mp dst hz ht',rfl⟩
      · exact Or.inl ⟨z,hz,rfl⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
