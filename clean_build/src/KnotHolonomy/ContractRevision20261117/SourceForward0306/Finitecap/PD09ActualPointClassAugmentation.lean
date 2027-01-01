import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ActualAugmentedTopCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08KroneckerChainEvaluation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap CurrentCoefficients
theorem pointCount_boundary (X : TopCat.{0}) : (awQChains X).d 1 0 ≫ pointCount X = 0 := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro σ
  rw [←Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,pointCount_simplex,Fin.sum_univ_two]
  simp
def rationalH0Count (X : TopCat.{0}) : (awQChains X).homology 0 ⟶ coeff :=
  chainKronecker ((awQChains X).sc 0) (pointCount X) (by
    change (awQChains X).d ((ComplexShape.down ℕ).prev 0) 0 ≫ pointCount X = 0
    have hp : (ComplexShape.down ℕ).prev 0 = 1 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    rw [hp]; exact pointCount_boundary X)
theorem rationalH0Count_readback (X : TopCat.{0}) :
    (awQChains X).homologyπ 0 ≫ rationalH0Count X =
      (awQChains X).iCycles 0 ≫ pointCount X :=
  chainKronecker_π _ _ _
#print axioms rationalH0Count
#print axioms rationalH0Count_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
