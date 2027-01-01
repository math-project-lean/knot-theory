import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubePrimitive
noncomputable section
set_option autoImplicit false
open Set Function
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev permN (n : ℕ) := Equiv.Perm (Fin n)
def axesJoin (p q : ℕ) : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
def blockPerm (p q : ℕ) (w : permN p × permN q) : permN (p+q) := (axesJoin p q).permCongr (w.1.sumCongr w.2)
theorem blockPerm_injective (p q : ℕ) : Injective (blockPerm p q) :=
  (axesJoin p q).permCongr.injective.comp Equiv.Perm.sumCongrHom_injective
theorem blockPerm_sign (p q : ℕ) (w : permN p × permN q) :
    (Equiv.Perm.sign (blockPerm p q w) : ℤ) = (Equiv.Perm.sign w.1 : ℤ) * (Equiv.Perm.sign w.2 : ℤ) := by
  simp [blockPerm,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]
theorem missed_first_block (p q : ℕ) (π : permN (p+q)) (miss : π ∉ range (blockPerm p q)) :
    ∃ i : Fin p, p ≤ (π.symm (Fin.castAdd q i)).val := by
  classical
  by_contra! all
  let e := axesJoin p q
  let η := e.permCongr.symm π
  have recπ : e.permCongr η = π := e.permCongr.apply_symm_apply π
  have maps : MapsTo η.symm (range Sum.inl) (range Sum.inl) := by
    rintro u ⟨i,rfl⟩
    let j : Fin p := ⟨_,all i⟩
    refine ⟨j,e.injective ?_⟩
    have h : e (η.symm (Sum.inl i)) = π.symm (e (Sum.inl i)) := by
      apply π.injective
      rw [Equiv.apply_symm_apply,←recπ,Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    rw [h];apply Fin.ext;change j.val = (π.symm (Fin.castAdd q i)).val;rfl
  obtain ⟨w,hw⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
  apply miss
  refine ⟨(w.1.symm,w.2.symm),?_⟩
  change e.permCongr _ = π
  rw [←recπ];apply congrArg e.permCongr
  exact congrArg Equiv.symm hw |>.trans (Equiv.symm_symm η)
theorem sum_preserved_blocks {M : Type*} [AddCommMonoid M] (p q : ℕ) (F : permN (p+q) → M)
    (small : ∀ π, (∃ i : Fin p, p ≤ (π.symm (Fin.castAdd q i)).val) → F π = 0) :
    ∑ π, F π = ∑ w, F (blockPerm p q w) := by
  classical
  let e : (permN p × permN q) ↪ permN (p+q) := ⟨_,blockPerm_injective p q⟩
  change (∑ π, F π) = ∑ w, F (e w)
  rw [←Finset.sum_map Finset.univ e F]
  symm; apply Finset.sum_subset (Finset.subset_univ _)
  intro π _ h
  apply small π (missed_first_block p q π ?_)
  rintro ⟨w,rfl⟩;apply h; exact Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩
#print axioms sum_preserved_blocks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
