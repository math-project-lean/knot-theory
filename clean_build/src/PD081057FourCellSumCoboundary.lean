import PD081057FourCellSumMap
import PD081057LocalCoboundaryV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Both terms are retained, before taking cycles or homology. -/
theorem actual_four_sum_coboundary (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (ell : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff) :
    complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q) ≫
      actualFourSumCapMap Y K L U V (p+1) q (((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ell) =
      (actualFourCellChains Y K L U V).d (p+q+1) (p+q) ≫ actualFourSumCapMap Y K L U V p q ell -
      ((-1:ℤ)^p) • (actualFourSumCapMap Y K L U V p (q+1) ell ≫
        (awQChains (subsetPair Y (U ∩ V)).left).d (q+1) q) := by
  have : Mono ((qPush (subsetPair Y (U ∩ V)).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y (U ∩ V) q)
  apply (cancel_mono ((qPush (subsetPair Y (U ∩ V)).hom).f q)).mp
  have hg : (awQChains (subsetPair Y (U ∩ V)).left).d (q+1) q ≫ (qPush (subsetPair Y (U ∩ V)).hom).f q =
      (qPush (subsetPair Y (U ∩ V)).hom).f (q+1) ≫ (awQChains Y).d (q+1) q :=
    ((qPush (subsetPair Y (U ∩ V)).hom).comm (q+1) q).symm
  have hs := (actualFourCellForget Y K L U V).comm (p+q+1) (p+q)
  have hp := ((unionSmallPair Y Kᶜ Lᶜ).chainComplexπ coeff).comm (p+1) p
  change degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ _ =
    (awQChains Y).d (p+1) p ≫ degreeπ (unionSmallPair Y Kᶜ Lᶜ) p at hp
  have he : (awQChains Y).d (p+1) p ≫ (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ ell) =
      degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ (((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ell) := by
    rw [←Category.assoc,←hp,Category.assoc]
  have hc := coboundary_cap Y SC20.actual PD01Data.actual PD02Data.actual p q
    (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ ell)
  rw [he] at hc
  change complexCast (awQChains Y) (by omega : p+q+1=(p+1)+q) ≫ _ = _ at hc
  have ht := complexCast_natural (actualFourCellForget Y K L U V)
    (by omega : p+q+1=(p+1)+q)
  rw [Preadditive.sub_comp,Preadditive.zsmul_comp]
  simp only [Category.assoc]
  rw [hg]
  simp only [←Category.assoc]
  rw [actualFourSumCapMap_readback]
  simp only [Category.assoc,actualFourSumCapMap_readback]
  rw [←Category.assoc,←ht,Category.assoc,hc,Preadditive.comp_sub,Preadditive.comp_zsmul]
  simp only [←Category.assoc]
  rw [hs]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
