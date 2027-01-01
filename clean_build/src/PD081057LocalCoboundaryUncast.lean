import PD081057LocalCoboundaryV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024
variable (Y : TopCat.{0}) (K U : Set Y)
theorem actual_local_coboundary_uncast (p q : ℕ)
    (ell : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    actualLocalCapMap Y K U (p+1) q
      ((relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ ell) =
    (actualLocalSmallChains Y K U).d ((p+1)+q) (p+q) ≫ actualLocalCapMap Y K U p q ell -
      ((-1:ℤ)^p) • (complexCast (actualLocalSmallChains Y K U)
        (by omega : (p+1)+q=p+(q+1)) ≫ actualLocalCapMap Y K U p (q+1) ell ≫
        (awQChains (subsetPair Y U).left).d (q+1) q) := by
  have h := complexCast_remove _ _ (actual_local_coboundary Y K U p q ell)
  simpa only [Preadditive.comp_sub,Preadditive.comp_zsmul,← Category.assoc,complexCast_d] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
