import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open Set
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
/-- Take the actual relative cap pieces. The finite hull is compact in the
physical closed half and contains K in *relative* interior, including seam points. -/
theorem relative_signed_support {F : Set Y} (closedF : IsClosed F) (K O : Set F)
    (kc : IsCompact K) (oO : IsOpen O) (kO : K ⊆ O)
    {ι : Type*} (a : Finset ι) (P : ι → Set Y) (cp : ∀ i,IsCompact (P i))
    (fit : ∀ i ∈ a,(Subtype.val : F → Y) ⁻¹' P i ⊆ O)
    (inside : (Subtype.val : F → Y) '' K ⊆ interior (⋃ i ∈ a,P i)) :
    let C := ⋃ i ∈ a,(Subtype.val : F → Y) ⁻¹' P i
    K ⊆ interior C ∧ IsCompact C ∧ closure C ⊆ O := by
  intro C
  have eq : C = (Subtype.val : F → Y) ⁻¹' (⋃ i ∈ a,P i) := by simp [C,preimage_iUnion]
  have ch : IsCompact (⋃ i ∈ a,P i) := a.isCompact_biUnion (fun i _ => cp i)
  have cc : IsCompact C := by
    rw [eq]; exact closedF.isClosedEmbedding_subtypeVal.isCompact_preimage ch
  refine ⟨?_,cc,?_⟩
  · intro x hx
    let V := (Subtype.val : F → Y) ⁻¹' interior (⋃ i ∈ a,P i)
    have vo : IsOpen V := isOpen_interior.preimage continuous_subtype_val
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (vo.mem_nhds (inside ⟨x,hx,rfl⟩))
    rw [eq]; exact preimage_mono interior_subset
  · rw [cc.isClosed.closure_eq]; intro z hz
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hz
    exact fit i hi hi'
#print axioms relative_signed_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
