import PD081057FourCellBoundaryCorrection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_four_sum_cap_add (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a b : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff) :
    actualFourSumCapMap Y K L U V p q (a+b) =
      actualFourSumCapMap Y K L U V p q a + actualFourSumCapMap Y K L U V p q b := by
  have : Mono ((qPush (subsetPair Y (U ∩ V)).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y (U ∩ V) q)
  apply (cancel_mono ((qPush (subsetPair Y (U ∩ V)).hom).f q)).mp
  rw [Preadditive.add_comp,actualFourSumCapMap_readback,actualFourSumCapMap_readback,
    actualFourSumCapMap_readback,Preadditive.comp_add,cap_add,Preadditive.comp_add]

/-- Two sum-relative cochains differing by dλ give homologous actual
intersection chains on one and the same closed four-cell input. -/
theorem actual_four_representative_correction (Y : TopCat.{0}) (K L U V : Set Y)
    (p q : ℕ)
    (a b : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff)
    (ell : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff)
    (hab : b = a + ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ell)
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : (actualFourCellChains Y K L U V).d (p+q+1) (p+q) c = 0) :
    ∃ w : (awQChains (subsetPair Y (U ∩ V)).left).X (q+1),
      (awQChains (subsetPair Y (U ∩ V)).left).d (q+1) q w =
        actualFourSumCapMap Y K L U V (p+1) q b
          (complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q) c) -
        actualFourSumCapMap Y K L U V (p+1) q a
          (complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q) c) := by
  obtain ⟨w,hw⟩ := actual_four_sum_coboundary_boundary Y K L U V p q ell c hc
  refine ⟨w,?_⟩
  rw [hab,actual_four_sum_cap_add]
  change _ =
    (actualFourSumCapMap Y K L U V (p+1) q a) (complexCast _ _ c) +
    (actualFourSumCapMap Y K L U V (p+1) q
      (((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ell)) (complexCast _ _ c) -
    (actualFourSumCapMap Y K L U V (p+1) q a) (complexCast _ _ c)
  rw [add_sub_cancel_left]
  exact hw
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
