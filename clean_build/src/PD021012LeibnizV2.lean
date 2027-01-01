import PD021012DegreeCastV2
import PD021012Relative
noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01 DG01.RationalCap
/-- Original front cap differential in every positive output degree, including p=0 and q=0. -/
theorem original_leibniz (X : TopCat.{0}) (p q : ℕ) (A : (awQChains X).X p ⟶ coeff) :
 rationalAWChains X p (q+1) A ≫ (awQChains X).d (q+1) q =
 ((-1:ℤ)^p) • ((awQChains X).d (p+q+1) (p+q) ≫ rationalAWChains X p q A -
 chainCast X (by omega : p+q+1=(p+1)+q) ≫ rationalAWChains X (p+1) q ((awQChains X).d (p+1) p ≫ A)) := by
 apply (TopCat.toSSet.obj X).chainComplex_hom_ext
 intro s
 simp only [Preadditive.comp_zsmul,Preadditive.comp_sub]
 rw [raised_original_cap]
 simpa only [Category.assoc] using signed_generator_leibniz X p q A s

theorem canonical_leibniz (D : SC20Data) (C : PD01Data D)
 (X : TopCat.{0}) (p q : ℕ) (A : (awQChains X).X p ⟶ coeff) :
 C.cap X p (q+1) A ≫ (awQChains X).d (q+1) q =
 ((-1:ℤ)^p) • ((awQChains X).d (p+q+1) (p+q) ≫ C.cap X p q A -
 chainCast X (by omega : p+q+1=(p+1)+q) ≫ C.cap X (p+1) q ((awQChains X).d (p+1) p ≫ A)) := by
 simp only [C.cap_eq]
 exact original_leibniz X p q A

/-- The original complexes are unaugmented: every boundary out of degree zero vanishes. -/
theorem unaugmented_zero (X : TopCat.{0}) (j : ℕ) : (awQChains X).d 0 j = 0 := by
 apply (awQChains X).shape
 simp

theorem canonical_zero_output (D : SC20Data) (C : PD01Data D)
 (X : TopCat.{0}) (p j : ℕ) (A : (awQChains X).X p ⟶ coeff) :
 C.cap X p 0 A ≫ (awQChains X).d 0 j = 0 := by
 rw [unaugmented_zero,Limits.comp_zero]
#print axioms canonical_leibniz
#print axioms canonical_zero_output
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
