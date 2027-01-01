import TE06OriginalGradedCochains
import TE06OriginalRawCupGraded

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

theorem originalCochain_cast_zsmul (X : TopCat.{0}) {p q : ℕ} (h : p=q) (e : ℤ)
    (a : RationalFunctional X p) :
    cast (congrArg (RationalFunctional X) h) (e • a) =
      e • cast (congrArg (RationalFunctional X) h) a := by
  cases h
  rfl

theorem originalGradedCup_assoc (X : TopCat.{0}) (a b c : OriginalGradedCochain X) :
    originalGradedCohomologous X (originalGradedCup X (originalGradedCup X a b) c)
      (originalGradedCup X a (originalGradedCup X b c)) := by
  rcases a with ⟨p,a⟩
  rcases b with ⟨q,b⟩
  rcases c with ⟨r,c⟩
  refine ⟨(Nat.add_assoc p q r).symm, ?_⟩
  change OriginalCohomologous X (p+q+r)
    (originalRawCupFunctional X (p+q) r (originalRawCupFunctional X p q a b) c)
    (cast (congrArg (RationalFunctional X) (Nat.add_assoc p q r).symm)
      (originalRawCupFunctional X p (q+r) a (originalRawCupFunctional X q r b c)))
  have h : originalRawCupFunctional X (p+q) r (originalRawCupFunctional X p q a b) c =
       cast (congrArg (RationalFunctional X) (Nat.add_assoc p q r).symm)
        (originalRawCupFunctional X p (q+r) a (originalRawCupFunctional X q r b c)) :=
    (originalRawCup_associative X p q r a b c).trans
      (originalRawCupAt_cast_grade X p (q+r) (p+q+r) (Nat.add_assoc p q r).symm
        a (originalRawCupFunctional X q r b c)).symm
  rw [← h]
  exact originalCohomologous_refl X _ _

theorem originalGradedCup_swap (X : TopCat.{0}) (a b : OriginalGradedCochain X)
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle X b) :
    originalGradedCohomologous X (originalGradedCup X b a)
      (originalGradedScale X ((-1 : ℤ)^(a.1*b.1)) (originalGradedCup X a b)) := by
  rcases a with ⟨p,a⟩
  rcases b with ⟨q,b⟩
  let h : p+q=q+p := Nat.add_comm p q
  let t : Bidegree (q+p) := ⟨(p,q),h⟩
  refine ⟨h, ?_⟩
  change OriginalCohomologous X (q+p) (originalRawCupFunctional X q p b a)
    (cast (congrArg (RationalFunctional X) h) (((-1 : ℤ)^(p*q)) •
      originalRawCupFunctional X p q a b))
  rw [originalCochain_cast_zsmul X h, originalRawCupAt_cast_grade X p q (q+p) h a b]
  exact originalRawCupAt_cohomologous_reversal X (q+p) t a b ha hb

theorem originalGradedSameCochain (X : TopCat.{0}) {a b : OriginalGradedCochain X}
    (h : a=b) : originalGradedCohomologous X a b := by
  cases h
  exact originalGradedCohomologous_refl X a

#print axioms originalGradedCup_assoc
#print axioms originalGradedCup_swap
#print axioms originalGradedSameCochain

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
