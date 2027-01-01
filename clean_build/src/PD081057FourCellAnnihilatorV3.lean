import PD081057FourCellForget
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_cap_annihilator (Y : TopCat.{0}) (A : Set Y) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ coeff)
    (ha : (qPush (subsetPair Y A).hom).f p ≫ a = 0) :
    (qPush (subsetPair Y A).hom).f (p+q) ≫ PD01Data.actual.cap Y p q a = 0 := by
  have hn := PD02Data.actual.natural (subsetPair Y A).hom p q a
  rw [ha] at hn
  have hz : PD01Data.actual.cap (subsetPair Y A).left p q 0 = 0 := by
    have hh := cap_add SC20.actual PD01Data.actual (subsetPair Y A).left p q 0 0
    simp only [add_zero] at hh
    exact (add_eq_left.mp hh.symm)
  exact hn.trans ((congrArg (fun f => f ≫ (qPush (subsetPair Y A).hom).f q) hz).trans (zero_comp))

theorem actual_cap_subspace_zero (Y : TopCat.{0}) (A : Set Y) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ coeff) :
    (qPush (subsetPair Y A).hom).f (p+q) ≫ PD01Data.actual.cap Y p q a ≫
      pairπ (subsetPair Y A) q = 0 := by
  have h := congrArg (fun f => f ≫ pairπ (subsetPair Y A) q)
    (PD02Data.actual.natural (subsetPair Y A).hom p q a)
  change ((qPush (subsetPair Y A).hom).f (p+q) ≫ PD01Data.actual.cap Y p q a) ≫
    pairπ (subsetPair Y A) q =
    (PD01Data.actual.cap (subsetPair Y A).left p q
      ((qPush (subsetPair Y A).hom).f p ≫ a) ≫ (qPush (subsetPair Y A).hom).f q) ≫
        pairπ (subsetPair Y A) q at h
  calc
    _ = PD01Data.actual.cap (subsetPair Y A).left p q
      ((qPush (subsetPair Y A).hom).f p ≫ a) ≫
        (qPush (subsetPair Y A).hom).f q ≫ pairπ (subsetPair Y A) q := by
          simpa only [Category.assoc] using h
    _ = 0 := by rw [support_to_relative_zero,comp_zero]

/-- A cochain annihilating both separate complement chain spaces has actual
four-cell cap supported in the intersection. No union-denominator identification. -/
theorem actual_four_annihilator_zero (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ coeff)
    (hK : (qPush (subsetPair Y Kᶜ).hom).f p ≫ a = 0)
    (hL : (qPush (subsetPair Y Lᶜ).hom).f p ≫ a = 0) :
    (actualFourCellForget Y K L U V).f (p+q) ≫ PD01Data.actual.cap Y p q a ≫
      pairπ (subsetPair Y (U ∩ V)) q = 0 := by
  unfold actualFourCellForget
  apply (Y.smallSingularSubcomplex (actualFourCellCover K L U V)).toSSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  change (toSSet.obj Y).ιChainComplex (R:=coeff) s.val ≫
    PD01Data.actual.cap Y p q a ≫ pairπ (subsetPair Y (U ∩ V)) q = 0
  obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff Y _ s.val).mp s.property
  fin_cases i
  · have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) (U ∩ V)
        (Opposite.op ⦋p+q⦌) s.val).mpr hi
    obtain ⟨t,ht⟩ := hm
    rw [← ht, ← SSet.ι_chainComplexMap_f, Category.assoc]
    change _ ≫ (qPush (subsetPair Y (U ∩ V)).hom).f (p+q) ≫
      PD01Data.actual.cap Y p q a ≫ pairπ (subsetPair Y (U ∩ V)) q = 0
    rw [actual_cap_subspace_zero Y (U ∩ V) p q a, comp_zero]
  · have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) Lᶜ
        (Opposite.op ⦋p+q⦌) s.val).mpr (fun x hx => (hi hx).2)
    obtain ⟨t,ht⟩ := hm
    rw [← ht, ← SSet.ι_chainComplexMap_f, Category.assoc]
    change _ ≫ (qPush (subsetPair Y Lᶜ).hom).f (p+q) ≫
      PD01Data.actual.cap Y p q a ≫ pairπ (subsetPair Y (U ∩ V)) q = 0
    rw [← Category.assoc ((qPush _).f _) _, actual_cap_annihilator Y Lᶜ p q a hL,
      zero_comp, comp_zero]
  · have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) Kᶜ
        (Opposite.op ⦋p+q⦌) s.val).mpr (fun x hx => (hi hx).1)
    obtain ⟨t,ht⟩ := hm
    rw [← ht, ← SSet.ι_chainComplexMap_f, Category.assoc]
    change _ ≫ (qPush (subsetPair Y Kᶜ).hom).f (p+q) ≫
      PD01Data.actual.cap Y p q a ≫ pairπ (subsetPair Y (U ∩ V)) q = 0
    rw [← Category.assoc ((qPush _).f _) _, actual_cap_annihilator Y Kᶜ p q a hK,
      zero_comp, comp_zero]
  · have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) Kᶜ
        (Opposite.op ⦋p+q⦌) s.val).mpr (fun x hx => (hi hx).1)
    obtain ⟨t,ht⟩ := hm
    rw [← ht, ← SSet.ι_chainComplexMap_f, Category.assoc]
    change _ ≫ (qPush (subsetPair Y Kᶜ).hom).f (p+q) ≫
      PD01Data.actual.cap Y p q a ≫ pairπ (subsetPair Y (U ∩ V)) q = 0
    rw [← Category.assoc ((qPush _).f _) _, actual_cap_annihilator Y Kᶜ p q a hK,
      zero_comp, comp_zero]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
