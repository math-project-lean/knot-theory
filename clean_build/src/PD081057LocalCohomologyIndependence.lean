import PD081057LocalCochainDifferenceV3
import PD081057LocalAbsoluteCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_local_homology_coboundary (Y : TopCat.{0}) (K U : Set Y)
    (a b : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0)
    (hb : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ b = 0)
    (ell : (relQ (subsetPair Y Kᶜ)).X 1 ⟶ coeff)
    (ab : a-b = (relQ (subsetPair Y Kᶜ)).d 2 1 ≫ ell) :
    actualLocalCapHom22 Y K U a ha = actualLocalCapHom22 Y K U b hb := by
  have hh : actualLocalCapMap Y K U 2 2 a =
      (actualLocalSmallChains Y K U).d 4 3 ≫ actualLocalCapMap Y K U 1 2 ell +
        actualLocalCapMap Y K U 1 3 ell ≫ (awQChains (subsetPair Y U).left).d 3 2 +
          actualLocalCapMap Y K U 2 2 b := by
    apply sub_eq_iff_eq_add.mp
    rw [← actual_local_cap_cochain_sub,ab,actual_local_cap_degree1_coboundary]
  have h := homologyMap_eq_of_middle
    (actualLocalCapShort22 Y K U a ha) (actualLocalCapShort22 Y K U b hb)
    (actualLocalCapMap Y K U 1 3 ell) (actualLocalCapMap Y K U 1 2 ell) hh
  unfold actualLocalCapHom22
  rw [h]

theorem actual_local_coclass_independent (Y : TopCat.{0}) (K U : Set Y)
    (a b : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0)
    (hb : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ b = 0)
    (same : actualCoclass Y Kᶜ 2 a ha = actualCoclass Y Kᶜ 2 b hb) :
    actualLocalCapHom22 Y K U a ha = actualLocalCapHom22 Y K U b hb := by
  obtain ⟨ell,he⟩ := actualCoclass_equivalent Y Kᶜ 2 a b ha hb same
  symm
  apply actual_local_homology_coboundary Y K U b a hb ha ell
  rw [he]
  abel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
