import PD081057AbsoluteComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

def originalRelativeCapShort (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) :
    (relQ P).sc' 5 4 3 ⟶ (awQChains P.right).sc' 3 2 1 :=
  ShortComplex.homMk (relativeAWChains P 2 3 a) (relativeAWChains P 2 2 a)
    (relativeAWChains P 2 1 a)
    (by
      change relativeAWChains P 2 3 a ≫ (awQChains P.right).d 3 2 =
        (relQ P).d 5 4 ≫ relativeAWChains P 2 2 a
      simpa only [ha, relAW_zero, zero_add] using (relLeibniz22 P a).symm)
    (by
      change relativeAWChains P 2 2 a ≫ (awQChains P.right).d 2 1 =
        (relQ P).d 4 3 ≫ relativeAWChains P 2 1 a
      simpa only [ha, relAW_zero, zero_add] using (relLeibniz21 P a).symm)

def originalRelativeCapHom (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) :
    (relQ P).homology 4 ⟶ (awQChains P.right).homology 2 :=
  ((relQ P).homologyIsoSc' 5 4 3 ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))).hom ≫
    ShortComplex.homologyMap (originalRelativeCapShort P a ha) ≫
      ((awQChains P.right).homologyIsoSc' 3 2 1 ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))).inv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
