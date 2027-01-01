import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07FromActualGC06
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
/-- Select boundary-centered balls first. Only centers in the remaining compact
core are used for interior balls; do not assume compactness of the open interior. -/
theorem boundary_first_subcover {Y : Type*} [TopologicalSpace Y]
    {F B M collar : Set Y} (hF : IsCompact F) (hB : IsCompact B) (split : F ⊆ B ∪ M)
    (U : B → Set Y) (V : M → Set Y)
    (uo : ∀ p, IsOpen (U p)) (vo : ∀ p, IsOpen (V p))
    (uc : ∀ p : B, p.val ∈ U p) (vc : ∀ p : M, p.val ∈ V p)
    (us : ∀ p, U p ⊆ collar) (vs : ∀ p, closure (V p) ⊆ M) :
    ∃ b : Finset B, ∃ i : Finset M,
      F ⊆ (⋃ p ∈ b, U p) ∪ (⋃ p ∈ i, V p) ∧
      (∀ p ∈ b, U p ⊆ collar) ∧
      (∀ p ∈ i, p.val ∈ F ∧ p.val ∉ (⋃ q ∈ b, U q) ∧ closure (V p) ⊆ M) := by
  classical
  obtain ⟨b,hb⟩ := hB.elim_finite_subcover U uo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,uc ⟨x,hx⟩⟩)
  let W := ⋃ p ∈ b, U p
  have wo : IsOpen W := isOpen_iUnion fun p => isOpen_iUnion fun _ => uo p
  let R := F \ W
  have rc : IsCompact R := hF.inter_right wo.isClosed_compl
  have rm : R ⊆ M := fun x hx => (split hx.1).resolve_left fun h => hx.2 (hb h)
  let f : R → M := fun x => ⟨x.val,rm x.property⟩
  obtain ⟨s,hs⟩ := rc.elim_finite_subcover (fun x : R => V (f x)) (fun x => vo _)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,vc (f ⟨x,hx⟩)⟩)
  refine ⟨b,s.image f,?_,fun p _ => us p,?_⟩
  · intro x hx
    by_cases h : x ∈ W
    · exact Or.inl h
    · obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (show x ∈ R from ⟨hx,h⟩))
      obtain ⟨hps,hxv⟩ := mem_iUnion.mp hp
      exact Or.inr (mem_iUnion.mpr ⟨f p,mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hps,hxv⟩⟩)
  · intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨x.property.1,x.property.2,vs _⟩
#print axioms boundary_first_subcover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
