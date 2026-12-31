import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupOpenQuotient

/-! # Hausdorffness of the actual open-piece quotient

The cross relation is a closed equality graph in E4. Transitivity and all
cross-piece identifications already used explicit center exclusion, so this
closed graph does not collapse the exceptional fibers.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalCrossGraph (d : ImmersedDisk K) : Set ((globalExteriorOpen d) × GlobalLocalPieces d) :=
  {p | (p.1.val : E4) = globalLocalMap d p.2}

theorem globalCrossGraph_isClosed (d : ImmersedDisk K) : IsClosed (globalCrossGraph d) :=
  isClosed_eq ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst)
    ((globalLocalMap_continuous d).comp continuous_snd)

def globalCrossPair (d : ImmersedDisk K) :
    ((globalExteriorOpen d) × GlobalLocalPieces d) → GlobalBlowupPieces d × GlobalBlowupPieces d :=
  Prod.map Sum.inl Sum.inr

theorem globalCrossPair_isClosedEmbedding (d : ImmersedDisk K) : IsClosedEmbedding (globalCrossPair d) :=
  IsClosedEmbedding.inl.prodMap IsClosedEmbedding.inr

theorem globalBlowupRel_closed_decomposition (d : ImmersedDisk K) :
    {p : GlobalBlowupPieces d × GlobalBlowupPieces d | globalBlowupRel d p.1 p.2} =
      diagonal (GlobalBlowupPieces d) ∪ globalCrossPair d '' globalCrossGraph d ∪
        Prod.swap '' (globalCrossPair d '' globalCrossGraph d) := by
  apply Subset.antisymm
  · rintro ⟨a, b⟩ h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact Or.inl (Or.inl (congrArg Sum.inl h))
      | inr b => exact Or.inl (Or.inr ⟨(a, b), h, rfl⟩)
    | inr a =>
      cases b with
      | inl b => exact Or.inr ⟨(Sum.inl b, Sum.inr a), ⟨(b, a), h.symm, rfl⟩, rfl⟩
      | inr b => exact Or.inl (Or.inl (congrArg Sum.inr h))
  · intro p h
    rcases h with (h | h) | h
    · have he : p.1 = p.2 := h
      change globalBlowupRel d p.1 p.2
      rw [he]
      exact (globalBlowupRel_equivalence d).refl p.2
    · rcases h with ⟨q, hq, rfl⟩
      exact hq
    · rcases h with ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      exact hz.symm

/-- The actual equivalence relation is closed in the product of actual piece spaces. -/
theorem globalBlowupRel_isClosed (d : ImmersedDisk K) :
    IsClosed {p : GlobalBlowupPieces d × GlobalBlowupPieces d | globalBlowupRel d p.1 p.2} := by
  rw [globalBlowupRel_closed_decomposition]
  have hc := (globalCrossPair_isClosedEmbedding d).isClosedMap _ (globalCrossGraph_isClosed d)
  exact (isClosed_diagonal.union hc).union
    ((Homeomorph.prodComm (GlobalBlowupPieces d) (GlobalBlowupPieces d)).isClosedMap _ hc)

instance globalBlowup_t2Space (d : ImmersedDisk K) : T2Space (GlobalBlowup d) := by
  apply (t2Space_iff_of_isOpenQuotientMap (globalBlowupQuotient_isOpenQuotientMap d)).mpr
  simpa only [globalBlowupQuotient_eq_iff] using globalBlowupRel_isClosed d

end KnotHolonomy.Dots.Development.ImmersedCobordism
