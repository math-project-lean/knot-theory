import PD081057ShortRepresentativeV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_local_graded_representative (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0)
    (z : (actualLocalSmallChains Y K U).cycles (p+q))
    (w : (awQChains (subsetPair Y U).left).cycles q)
    (h : actualLocalCapMap Y K U p q a ((actualLocalSmallChains Y K U).iCycles (p+q) z) =
      (awQChains (subsetPair Y U).left).iCycles q w) :
    actualLocalGradedCap Y K U p a ha q
      ((actualLocalSmallChains Y K U).homologyπ (p+q) z) =
        (awQChains (subsetPair Y U).left).homologyπ q w := by
  cases q with
  | zero =>
    unfold actualLocalGradedCap gradedZeroHomologyMap
    apply actual_short_representative
    exact h
  | succ q =>
    unfold actualLocalGradedCap gradedPositiveHomologyMap
    apply actual_short_representative
    exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
