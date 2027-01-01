import PD021012GeneratorBoundaryV2
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01 DG01.RationalCap
theorem raised_cochain_boundary (X : TopCat.{0}) (p q : ℕ)
 (A : (awQChains X).X p ⟶ coeff) (s : simplex X (p+q+1)) :
 (TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedFront p q) s) ≫
 (awQChains X).d (p+1) p ≫ A ≫
 (TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedBack p q) s) =
 ∑ i : Fin (p+2), ((-1:ℤ)^i.val) • awTerm X A s
   (SimplexCategory.δ i ≫ raisedFront p q) (raisedBack p q) := by
 simp only [←Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp,Preadditive.zsmul_comp]
 apply Finset.sum_congr rfl
 intro i _
 change _ • (((TopCat.toSSet.obj X).ιChainComplex
   (awSelect X (SimplexCategory.δ i) (awSelect X (raisedFront p q) s)) ≫ A) ≫
   (TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedBack p q) s)) = _
 rw [awSelect_comp,Category.assoc]
 rfl

theorem signed_generator_leibniz (X : TopCat.{0}) (p q : ℕ)
 (A : (awQChains X).X p ⟶ coeff) (s : simplex X (p+q+1)) :
 (TopCat.toSSet.obj X).ιChainComplex s ≫ rationalAWChains X p (q+1) A ≫ (awQChains X).d (q+1) q =
 ((-1:ℤ)^p) •
 ((TopCat.toSSet.obj X).ιChainComplex s ≫ (awQChains X).d (p+q+1) (p+q) ≫ rationalAWChains X p q A -
  ((TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedFront p q) s) ≫
   (awQChains X).d (p+1) p ≫ A ≫
   (TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedBack p q) s))) := by
 rw [raised_cochain_boundary,generator_boundary,add_sub_cancel_left,smul_smul]
 have h : ((-1:ℤ)^p)*((-1:ℤ)^p)=1 := by rw [←mul_pow]; norm_num
 rw [h,one_smul]
#print axioms signed_generator_leibniz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
