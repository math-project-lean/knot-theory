import PD021012LeibnizV2
noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap PD02Reentry1012
/-- All-degree, unaugmented boundary/naturality/support laws for the SAME PD01 cap. -/
structure PD02Data (D : SC20Data) (C : PD01Data D) where
 boundary : ∀ (X : TopCat.{0}) (p q : ℕ) (A : (awQChains X).X p ⟶ coeff),
  C.cap X p (q+1) A ≫ (awQChains X).d (q+1) q =
  ((-1:ℤ)^p) • ((awQChains X).d (p+q+1) (p+q) ≫ C.cap X p q A -
  chainCast X (by omega : p+q+1=(p+1)+q) ≫ C.cap X (p+1) q ((awQChains X).d (p+1) p ≫ A))
 unaugmented : ∀ (X : TopCat.{0}) (p j : ℕ) (A : (awQChains X).X p ⟶ coeff),
  C.cap X p 0 A ≫ (awQChains X).d 0 j = 0
 natural : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ) (A : (awQChains Y).X p ⟶ coeff),
  (qPush f).f (p+q) ≫ C.cap Y p q A = C.cap X p q ((qPush f).f p ≫ A) ≫ (qPush f).f q
 supported : ∀ (P : TopPair.{0}) (p q : ℕ)
  (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff),
  (qPush P.hom).f (p+q) ≫ C.cap P.right p q (pairπ P p ≫ A) = 0
namespace PD02Data
theorem ofActual (D : SC20Data) (C : PD01Data D) : PD02Data D C where
 boundary := canonical_leibniz D C
 unaugmented := canonical_zero_output D C
 natural := PD02Reentry1011.cap_natural D C
 supported := supported_zero D C

theorem actual : PD02Data SC20.actual PD01Data.actual := ofActual SC20.actual PD01Data.actual
end PD02Data
#print axioms PD02Data.actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
