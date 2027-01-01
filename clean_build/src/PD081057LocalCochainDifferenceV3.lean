import PD081057LocalCapHomology
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_local_cap_cochain_sub (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a b : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    actualLocalCapMap Y K U p q (a-b) =
      actualLocalCapMap Y K U p q a - actualLocalCapMap Y K U p q b := by
  have : Mono ((qPush (subsetPair Y U).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U q)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f q)).mp
  rw [Preadditive.sub_comp,actual_local_relative_readback,
    actual_local_relative_readback,actual_local_relative_readback,relAW_sub,
    Preadditive.comp_sub]

theorem actual_local_cap_degree1_coboundary (Y : TopCat.{0}) (K U : Set Y)
    (ell : (relQ (subsetPair Y Kᶜ)).X 1 ⟶ coeff) :
    actualLocalCapMap Y K U 2 2 ((relQ (subsetPair Y Kᶜ)).d 2 1 ≫ ell) =
      (actualLocalSmallChains Y K U).d 4 3 ≫ actualLocalCapMap Y K U 1 2 ell +
      actualLocalCapMap Y K U 1 3 ell ≫ (awQChains (subsetPair Y U).left).d 3 2 := by
  have : Mono ((qPush (subsetPair Y U).hom).f 2) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U 2)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f 2)).mp
  have hg : (awQChains (subsetPair Y U).left).d 3 2 ≫ (qPush (subsetPair Y U).hom).f 2 =
      (qPush (subsetPair Y U).hom).f 3 ≫ (awQChains (subsetPair Y Kᶜ).right).d 3 2 := by
    exact ((qPush (subsetPair Y U).hom).comm 3 2).symm
  have hc := (eq_sub_iff_add_eq.mp (relLeibniz12 (subsetPair Y Kᶜ) ell)).symm
  rw [actual_local_relative_readback,hc,Preadditive.comp_add,Preadditive.add_comp,
    Category.assoc,actual_local_relative_readback,Category.assoc,hg]
  simp only [← Category.assoc]
  rw [actual_local_relative_readback,(actualLocalToRelative Y K U).comm 4 3]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
