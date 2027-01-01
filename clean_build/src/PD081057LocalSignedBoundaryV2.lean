import PD081057LocalCapMap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_local_closed_boundary (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    actualLocalCapMap Y K U p (q+1) a ≫ (awQChains (subsetPair Y U).left).d (q+1) q =
      ((-1:ℤ)^p) • ((actualLocalSmallChains Y K U).d (p+q+1) (p+q) ≫
        actualLocalCapMap Y K U p q a) := by
  have : Mono ((qPush (subsetPair Y U).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U q)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f q)).mp
  have hg : (awQChains (subsetPair Y U).left).d (q+1) q ≫
      (qPush (subsetPair Y U).hom).f q =
      (qPush (subsetPair Y U).hom).f (q+1) ≫ (awQChains Y).d (q+1) q := by
    exact ((qPush (subsetPair Y U).hom).comm (q+1) q).symm
  have hs : (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+(q+1)) ≫
      (awQChains Y).d (p+q+1) (p+q) =
      (actualLocalSmallChains Y K U).d (p+q+1) (p+q) ≫
        (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q) := by
    exact (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).comm _ _
  have hc := closed_cap_boundary Y SC20.actual PD01Data.actual PD02Data.actual p q
    (pairπ (subsetPair Y Kᶜ) p ≫ a) (relative_cocycle_ambient Y Kᶜ p a ha)
  rw [Category.assoc,hg,← Category.assoc,actualLocalCapMap_readback,
    Category.assoc,hc,Preadditive.comp_zsmul,← Category.assoc,hs,
    Category.assoc,← actualLocalCapMap_readback,Preadditive.zsmul_comp,Category.assoc]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
