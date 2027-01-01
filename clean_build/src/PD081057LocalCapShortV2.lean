import PD081057LocalRelativeReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_local_cap_commutes (Y : TopCat.{0}) (K U : Set Y) (p i j : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (h : relativeAWChains (subsetPair Y Kᶜ) p i a ≫ (awQChains (subsetPair Y Kᶜ).right).d i j =
      (relQ (subsetPair Y Kᶜ)).d (p+i) (p+j) ≫ relativeAWChains (subsetPair Y Kᶜ) p j a) :
    actualLocalCapMap Y K U p i a ≫ (awQChains (subsetPair Y U).left).d i j =
      (actualLocalSmallChains Y K U).d (p+i) (p+j) ≫ actualLocalCapMap Y K U p j a := by
  have : Mono ((qPush (subsetPair Y U).hom).f j) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U j)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f j)).mp
  have hg : (qPush (subsetPair Y U).hom).f i ≫
      (awQChains (subsetPair Y Kᶜ).right).d i j =
      (awQChains (subsetPair Y U).left).d i j ≫ (qPush (subsetPair Y U).hom).f j := by
    exact (qPush (subsetPair Y U).hom).comm i j
  rw [Category.assoc, ← hg,
    ← Category.assoc,actual_local_relative_readback,Category.assoc,h,
    ← Category.assoc,(actualLocalToRelative Y K U).comm (p+i) (p+j),
    Category.assoc,← actual_local_relative_readback,← Category.assoc]

def actualLocalCapShort22 (Y : TopCat.{0}) (K U : Set Y)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    (actualLocalSmallChains Y K U).sc' 5 4 3 ⟶
      (awQChains (subsetPair Y U).left).sc' 3 2 1 :=
  ShortComplex.homMk (actualLocalCapMap Y K U 2 3 a)
    (actualLocalCapMap Y K U 2 2 a) (actualLocalCapMap Y K U 2 1 a)
    (actual_local_cap_commutes Y K U 2 3 2 a (by
      simpa only [ha,relAW_zero,zero_add] using (relLeibniz22 (subsetPair Y Kᶜ) a).symm))
    (actual_local_cap_commutes Y K U 2 2 1 a (by
      simpa only [ha,relAW_zero,zero_add] using (relLeibniz21 (subsetPair Y Kᶜ) a).symm))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
