import PD081057FourCellForget
import PD081057LocalGradedAbsolute
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_four_left_cap (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q) ≫
      actualLocalAbsoluteGradedCap Y K U hK hU inside p q a ha =
    HomologicalComplex.homologyMap (actualFourToLocalLeft Y K L U V) (p+q) ≫
      actualLocalGradedCap Y K U p a ha q := by
  rw [←actual_four_left_forget,HomologicalComplex.homologyMap_comp,
    Category.assoc,actual_local_absolute_graded_small]

theorem actual_four_right_cap (Y : TopCat.{0}) (K L U V : Set Y)
    (hL : IsClosed L) (hV : IsOpen V) (inside : L ⊆ V) (p q : ℕ)
    (a : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Lᶜ)).d (p+1) p ≫ a = 0) :
    HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q) ≫
      actualLocalAbsoluteGradedCap Y L V hL hV inside p q a ha =
    HomologicalComplex.homologyMap (actualFourToLocalRight Y K L U V) (p+q) ≫
      actualLocalGradedCap Y L V p a ha q := by
  rw [←actual_four_right_forget,HomologicalComplex.homologyMap_comp,
    Category.assoc,actual_local_absolute_graded_small]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
