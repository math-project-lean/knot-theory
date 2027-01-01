import PD021012FiniteSplice
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01 DG01.RationalCap
/-- All-degree original generator boundary split. The duplicated junction has been cancelled. -/
theorem generator_boundary (X : TopCat.{0}) (p q : ℕ)
 (A : (awQChains X).X p ⟶ coeff) (s : simplex X (p+q+1)) :
 (TopCat.toSSet.obj X).ιChainComplex s ≫ (awQChains X).d (p+q+1) (p+q) ≫ rationalAWChains X p q A =
 (∑ i : Fin (p+2), ((-1:ℤ)^i.val) • awTerm X A s
   (SimplexCategory.δ i ≫ raisedFront p q) (raisedBack p q)) +
 ((-1:ℤ)^p) • ((TopCat.toSSet.obj X).ιChainComplex s ≫ rationalAWChains X p (q+1) A ≫ (awQChains X).d (q+1) q) := by
 rw [awInputBoundary_terms]
 refine Eq.trans ?_ (congrArg (fun t =>
   (∑ i : Fin (p+2), ((-1:ℤ)^i.val) • awTerm X A s
     (SimplexCategory.δ i ≫ raisedFront p q) (raisedBack p q)) + ((-1:ℤ)^p) • t)
   (awOutputBoundary_terms X p q A s)).symm
 apply finite_splice p q
 · intro i
   rw [low_front,low_back]
 · intro i
   rw [high_front,high_back]
 · rw [junction_front,junction_back]
#print axioms generator_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
