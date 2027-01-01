import PD081057FourCellSumCoboundary
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- The coboundary correction is a boundary INSIDE U∩V, not merely after
ambient inclusion. Degree zero q is included; p is the correction degree. -/
theorem actual_four_sum_coboundary_boundary (Y : TopCat.{0}) (K L U V : Set Y)
    (p q : ℕ)
    (ell : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff)
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : (actualFourCellChains Y K L U V).d (p+q+1) (p+q) c = 0) :
    ∃ b : (awQChains (subsetPair Y (U ∩ V)).left).X (q+1),
      (awQChains (subsetPair Y (U ∩ V)).left).d (q+1) q b =
        actualFourSumCapMap Y K L U V (p+1) q
          (((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ell)
          (complexCast (actualFourCellChains Y K L U V)
            (by omega : p+q+1=(p+1)+q) c) := by
  have h := ConcreteCategory.congr_hom
    (actual_four_sum_coboundary Y K L U V p q ell) c
  change actualFourSumCapMap Y K L U V (p+1) q _ (complexCast _ _ c) =
    actualFourSumCapMap Y K L U V p q ell
      ((actualFourCellChains Y K L U V).d (p+q+1) (p+q) c) -
    ((-1:ℤ)^p) • ((awQChains (subsetPair Y (U ∩ V)).left).d (q+1) q
      (actualFourSumCapMap Y K L U V p (q+1) ell c)) at h
  rw [hc,map_zero,zero_sub] at h
  refine ⟨-(((-1:ℤ)^p) • (actualFourSumCapMap Y K L U V p (q+1) ell c)),?_⟩
  rw [map_neg,map_zsmul]
  exact h.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
