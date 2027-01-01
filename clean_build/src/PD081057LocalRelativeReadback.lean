import PD081057LocalCapMap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

abbrev actualLocalToRelative (Y : TopCat.{0}) (K U : Set Y) :
    actualLocalSmallChains Y K U ⟶ relQ (subsetPair Y Kᶜ) :=
  SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff ≫
    (TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplexπ coeff

theorem actual_local_relative_readback (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    actualLocalCapMap Y K U p q a ≫ (qPush (subsetPair Y U).hom).f q =
      (actualLocalToRelative Y K U).f (p+q) ≫ relativeAWChains (subsetPair Y Kᶜ) p q a := by
  rw [actualLocalCapMap_readback]
  change _ = (_ ≫ pairπ (subsetPair Y Kᶜ) (p+q)) ≫ relativeAWChains _ _ _ _
  rw [Category.assoc,relativeAWChains_π]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
