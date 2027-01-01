import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD01
import PD021011Receiver
noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01 DG01.RationalCap
/-- Actual supported chains vanish with a relative cochain, all degrees including zero. -/
theorem supported_zero (D : SC20Data) (C : PD01Data D) (P : TopPair.{0}) (p q : ℕ)
 (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff) :
 (qPush P.hom).f (p+q) ≫ C.cap P.right p q (pairπ P p ≫ A) = 0 := by
 rw [C.cap_eq]
 exact support_relativeAW_annihilates P p q A
/-- PD03-facing actual relative chain descent, with the unchanged original pair quotient. -/
def relativeCap (D : SC20Data) (C : PD01Data D) (P : TopPair.{0}) (p q : ℕ)
 (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff) :=
 pairDegreeDesc P (p+q) (C.cap P.right p q (pairπ P p ≫ A)) (supported_zero D C P p q A)
theorem relativeCap_readback (D : SC20Data) (C : PD01Data D) (P : TopPair.{0}) (p q : ℕ)
 (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff) :
 pairπ P (p+q) ≫ relativeCap D C P p q A = C.cap P.right p q (pairπ P p ≫ A) :=
 pairDegreeDesc_π _ _ _ _
#print axioms relativeCap_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
