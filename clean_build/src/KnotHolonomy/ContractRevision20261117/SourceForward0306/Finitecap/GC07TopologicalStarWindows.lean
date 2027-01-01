import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07CompactStarRadius
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
/-- Compact Hausdorff star control without choosing a metric on the double.
Every pair of intersecting assigned neighborhoods sits in the one larger chart
chosen for the first center (independent of the second). -/
theorem topological_star_windows {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    {F : Set Y} (hF : IsCompact F) (W : F → Set Y) (op : ∀ p, IsOpen (W p)) (cen : ∀ p : F, p.val ∈ W p) :
    ∃ Q : F → Set Y, ∃ anchor : F → F, (∀ p, IsOpen (Q p) ∧ p.val ∈ Q p) ∧
      ∀ p q, (Q p ∩ Q q).Nonempty → Q p ∪ Q q ⊆ W (anchor p) := by
  classical
  choose A am ac aw using fun p : F => exists_mem_nhds_isClosed_subset ((op p).mem_nhds (cen p))
  let V := fun p : F => interior (A p)
  have cV (p : F) : p.val ∈ V p := mem_interior_iff_mem_nhds.mpr (am p)
  obtain ⟨s,sub⟩ := hF.elim_finite_subcover V (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,cV ⟨x,hx⟩⟩)
  have ex (p : F) : ∃ k ∈ s, p.val ∈ V k := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (sub p.property)
    obtain ⟨hks,hx⟩ := mem_iUnion.mp hk
    exact ⟨k,hks,hx⟩
  choose k ks kp using ex
  let cut := fun (p i : F) => if p.val ∈ W i then W i else (A i)ᶜ
  have co (p i : F) : IsOpen (cut p i) := by
    dsimp [cut]; split <;> first | exact op _ | exact (ac _).isOpen_compl
  have cm (p i : F) : p.val ∈ cut p i := by
    dsimp [cut]; split <;> rename_i h
    · exact h
    · exact fun hA => h (aw _ hA)
  let Q := fun p : F => V (k p) ∩ ⋂ i ∈ s, cut p i
  refine ⟨Q,k,fun p => ⟨isOpen_interior.inter (isOpen_biInter_finset fun i _ => co p i),
    kp p,mem_iInter₂.mpr fun i _ => cm p i⟩,?_⟩
  intro p q inter
  obtain ⟨z,hzp,hzq⟩ := inter
  have zk : z ∈ A (k p) := interior_subset hzp.1
  have qk : q.val ∈ W (k p) := by
    by_contra hn
    have cc := mem_iInter₂.mp hzq.2 (k p) (ks p)
    exact (show z ∉ A (k p) by simpa [cut,hn] using cc) zk
  intro x hx
  obtain hp|hq := hx
  · exact aw _ (interior_subset hp.1)
  · simpa [cut,qk] using mem_iInter₂.mp hq.2 (k p) (ks p)
#print axioms topological_star_windows
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
