import PD081057LocalSignedBoundaryV2
import PD081057LocalAbsoluteCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Every nonnegative target degree uses the original signed graded homology
construction; target zero uses its separate unaugmented short complex. -/
def actualLocalGradedCap (Y : TopCat.{0}) (K U : Set Y) (p : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    ∀ q, (actualLocalSmallChains Y K U).homology (p+q) ⟶
      (awQChains (subsetPair Y U).left).homology q
  | 0 => gradedZeroHomologyMap (actualLocalSmallChains Y K U)
      (awQChains (subsetPair Y U).left) p (fun q => actualLocalCapMap Y K U p q a)
      (fun q => actual_local_closed_boundary Y K U p q a ha)
  | q+1 => gradedPositiveHomologyMap (actualLocalSmallChains Y K U)
      (awQChains (subsetPair Y U).left) p (fun q => actualLocalCapMap Y K U p q a)
      (fun q => actual_local_closed_boundary Y K U p q a ha) q

def actualLocalAbsoluteGradedCap (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    (awQChains Y).homology (p+q) ⟶ (awQChains (subsetPair Y U).left).homology q :=
  (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
    (actual_support_open_cover Y K U inside) (p+q)).inv ≫
      actualLocalGradedCap Y K U p a ha q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
