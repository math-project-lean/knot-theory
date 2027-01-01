import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCompactOverlap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- A finite cover of a compact set by open base neighborhoods, with compact
closed pieces lying in their ORIGINAL assigned local domains. This supplies
compact pairwise overlaps rather than assuming uniform flow times. -/
theorem compact_closed_shrinking_cover {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (S : Set X) (hS : IsCompact S) (U : S → Set X)
    (hU : ∀ p, IsOpen (U p)) (hpU : ∀ p : S, (p : X) ∈ U p) :
    ∃ t : Finset S, ∃ V L : S → Set X,
      (∀ p, IsOpen (V p) ∧ (p : X) ∈ V p ∧ V p ⊆ L p ∧
        IsClosed (L p) ∧ L p ⊆ U p ∧ IsCompact (S ∩ L p)) ∧
      S ⊆ ⋃ p ∈ t, V p := by
  classical
  have hex (p : S) : ∃ L : Set X, L ∈ nhds (p : X) ∧ IsClosed L ∧ L ⊆ U p :=
    exists_mem_nhds_isClosed_subset ((hU p).mem_nhds (hpU p))
  choose L hLn hLc hLU using hex
  have hv (p : S) : ∃ V : Set X, V ⊆ L p ∧ IsOpen V ∧ (p : X) ∈ V :=
    mem_nhds_iff.mp (hLn p)
  choose V hVL hVo hpV using hv
  have hcover : S ⊆ ⋃ p : S, V p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover V hVo hcover
  exact ⟨t,V,L,fun p => ⟨hVo p,hpV p,hVL p,hLc p,hLU p,hS.inter_right (hLc p)⟩,ht⟩

#print axioms compact_closed_shrinking_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
