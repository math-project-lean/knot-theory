import PD081057LocalCapAddV2
import PD081057LocalGradedCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024
variable (Y : TopCat.{0}) (A B : Set Y) (p : ℕ)
variable (a b : (relQ (subsetPair Y Aᶜ)).X p ⟶ coeff)
variable (ha : (relQ (subsetPair Y Aᶜ)).d (p+1) p ≫ a = 0)
variable (hb : (relQ (subsetPair Y Aᶜ)).d (p+1) p ≫ b = 0)
theorem actual_local_graded_add (q : ℕ) :
    actualLocalGradedCap Y A B p (a+b) (cocycle_add Y Aᶜ p a b ha hb) q =
      actualLocalGradedCap Y A B p a ha q + actualLocalGradedCap Y A B p b hb q := by
  let K := actualLocalSmallChains Y A B
  let T := awQChains (subsetPair Y B).left
  let La := fun q => actualLocalCapMap Y A B p q a
  let Lb := fun q => actualLocalCapMap Y A B p q b
  let Lab := fun q => actualLocalCapMap Y A B p q (a+b)
  have hLa := fun q => actual_local_closed_boundary Y A B p q a ha
  have hLb := fun q => actual_local_closed_boundary Y A B p q b hb
  have hLab := fun q => actual_local_closed_boundary Y A B p q (a+b) (cocycle_add Y Aᶜ p a b ha hb)
  cases q with
  | zero =>
    change gradedZeroHomologyMap K T p Lab hLab = gradedZeroHomologyMap K T p La hLa + gradedZeroHomologyMap K T p Lb hLb
    unfold gradedZeroHomologyMap
    have h : ShortComplex.homologyMap (gradedZeroShortMap K T p Lab hLab) =
        ShortComplex.homologyMap (gradedZeroShortMap K T p La hLa) + ShortComplex.homologyMap (gradedZeroShortMap K T p Lb hLb) := by
      rw [← ShortComplex.homologyMap_add]
      apply homologyMap_eq_of_middle _ _ 0 0
      change actualLocalCapMap Y A B p 0 (a+b) = K.d p (p-1) ≫ (0 : K.X (p-1) ⟶ T.X 0) +
        (0 : K.X p ⟶ T.X 1) ≫ T.d 1 0 + (actualLocalCapMap Y A B p 0 a + actualLocalCapMap Y A B p 0 b)
      simp only [comp_zero,zero_comp,zero_add]
      exact actual_local_cap_add Y A B p 0 a b
    rw [h,Preadditive.add_comp,Preadditive.comp_add]
  | succ q =>
    change gradedPositiveHomologyMap K T p Lab hLab q = gradedPositiveHomologyMap K T p La hLa q + gradedPositiveHomologyMap K T p Lb hLb q
    unfold gradedPositiveHomologyMap
    have h : ShortComplex.homologyMap (gradedPositiveShortMap K T p Lab hLab q) =
        ShortComplex.homologyMap (gradedPositiveShortMap K T p La hLa q) + ShortComplex.homologyMap (gradedPositiveShortMap K T p Lb hLb q) := by
      rw [← ShortComplex.homologyMap_add]
      apply homologyMap_eq_of_middle _ _ 0 0
      change actualLocalCapMap Y A B p (q+1) (a+b) = K.d (p+(q+1)) (p+q) ≫ (0 : K.X (p+q) ⟶ T.X (q+1)) +
        (0 : K.X (p+(q+1)) ⟶ T.X (q+2)) ≫ T.d (q+2) (q+1) + (actualLocalCapMap Y A B p (q+1) a + actualLocalCapMap Y A B p (q+1) b)
      simp only [comp_zero,zero_comp,zero_add]
      exact actual_local_cap_add Y A B p (q+1) a b
    rw [h,Preadditive.add_comp,Preadditive.comp_add]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
