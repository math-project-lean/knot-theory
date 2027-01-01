import TE06OriginalRawCupCohomologous
import TE06OriginalRawCupNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

abbrev OriginalGradedCochain (X : TopCat.{0}) :=
  Σ r : ℕ, RationalFunctional X r

def originalGradedCocycle (X : TopCat.{0}) (a : OriginalGradedCochain X) : Prop :=
  OriginalRationalCocycle X a.1 a.2

def originalGradedScale (X : TopCat.{0}) (e : ℤ) (a : OriginalGradedCochain X) :
    OriginalGradedCochain X := ⟨a.1,e • a.2⟩

def originalGradedCup (X : TopCat.{0}) (a b : OriginalGradedCochain X) :
    OriginalGradedCochain X := ⟨a.1+b.1,originalRawCupFunctional X a.1 b.1 a.2 b.2⟩

def originalGradedCohomologous (X : TopCat.{0}) (a b : OriginalGradedCochain X) : Prop :=
  ∃ h : b.1 = a.1, OriginalCohomologous X a.1 a.2 (cast (congrArg (RationalFunctional X) h) b.2)

theorem originalGradedCohomologous_refl (X : TopCat.{0}) (a : OriginalGradedCochain X) :
    originalGradedCohomologous X a a :=
  ⟨rfl, originalCohomologous_refl X a.1 a.2⟩

theorem originalGradedCohomologous_symm (X : TopCat.{0}) {a b : OriginalGradedCochain X}
    (h : originalGradedCohomologous X a b) : originalGradedCohomologous X b a := by
  rcases a with ⟨r,a⟩
  rcases b with ⟨s,b⟩
  rcases h with ⟨e,h⟩
  change s=r at e
  subst s
  exact ⟨rfl, originalCohomologous_symm X r a b h⟩

theorem originalGradedCohomologous_trans (X : TopCat.{0}) {a b c : OriginalGradedCochain X}
    (h : originalGradedCohomologous X a b) (k : originalGradedCohomologous X b c) :
    originalGradedCohomologous X a c := by
  rcases a with ⟨r,a⟩
  rcases b with ⟨s,b⟩
  rcases c with ⟨t,c⟩
  rcases h with ⟨e,h⟩
  change s=r at e
  subst s
  rcases k with ⟨e,k⟩
  change t=r at e
  subst t
  exact ⟨rfl, originalCohomologous_trans X r a b c h k⟩

theorem originalGradedCohomologous_scale (X : TopCat.{0}) (e : ℤ) {a b : OriginalGradedCochain X}
    (h : originalGradedCohomologous X a b) :
    originalGradedCohomologous X (originalGradedScale X e a) (originalGradedScale X e b) := by
  rcases a with ⟨r,a⟩
  rcases b with ⟨s,b⟩
  rcases h with ⟨j,h⟩
  change s=r at j
  subst s
  exact ⟨rfl, originalCohomologous_zsmul X r e a b h⟩

theorem originalGradedCup_cocycle (X : TopCat.{0}) {a b : OriginalGradedCochain X}
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle X b) :
    originalGradedCocycle X (originalGradedCup X a b) :=
  originalRawCupAt_cocycle X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2 ha hb

theorem originalGradedCup_congr_left (X : TopCat.{0}) {a a' b : OriginalGradedCochain X}
    (ha : originalGradedCohomologous X a a') (hb : originalGradedCocycle X b) :
    originalGradedCohomologous X (originalGradedCup X a b) (originalGradedCup X a' b) := by
  rcases a with ⟨r,a⟩
  rcases a' with ⟨s,a'⟩
  rcases ha with ⟨j,ha⟩
  change s=r at j
  subst s
  exact ⟨rfl,originalRawCupAt_cohomologous_left X (r+b.1) ⟨(r,b.1),rfl⟩ a a' b.2 ha hb⟩

theorem originalGradedCup_congr_right (X : TopCat.{0}) {a b b' : OriginalGradedCochain X}
    (ha : originalGradedCocycle X a) (hb : originalGradedCohomologous X b b') :
    originalGradedCohomologous X (originalGradedCup X a b) (originalGradedCup X a b') := by
  rcases b with ⟨r,b⟩
  rcases b' with ⟨s,b'⟩
  rcases hb with ⟨j,hb⟩
  change s=r at j
  subst s
  exact ⟨rfl,originalRawCupAt_cohomologous_right X (a.1+r) ⟨(a.1,r),rfl⟩ a.2 b b' ha hb⟩

theorem originalGradedCup_scale_left (X : TopCat.{0}) (e : ℤ) (a b : OriginalGradedCochain X) :
    originalGradedCup X (originalGradedScale X e a) b =
      originalGradedScale X e (originalGradedCup X a b) :=
  congrArg (fun f : RationalFunctional X (a.1+b.1) => (⟨a.1+b.1,f⟩ : OriginalGradedCochain X))
    (originalRawCupAt_zsmul_left X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2 e)

theorem originalGradedCup_scale_right (X : TopCat.{0}) (e : ℤ) (a b : OriginalGradedCochain X) :
    originalGradedCup X a (originalGradedScale X e b) =
      originalGradedScale X e (originalGradedCup X a b) :=
  congrArg (fun f : RationalFunctional X (a.1+b.1) => (⟨a.1+b.1,f⟩ : OriginalGradedCochain X))
    (originalRawCupAt_zsmul_right X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2 e)

theorem originalRawCupAt_cast_grade (X : TopCat.{0}) (p q r : ℕ) (h : p+q=r)
    (a : RationalFunctional X p) (b : RationalFunctional X q) :
    cast (congrArg (RationalFunctional X) h) (originalRawCupFunctional X p q a b) =
      originalRawCupAt X r ⟨(p,q),h⟩ a b := by
  subst r
  rfl

#print axioms originalGradedCohomologous_trans
#print axioms originalGradedCup_cocycle
#print axioms originalGradedCup_congr_left
#print axioms originalGradedCup_congr_right
#print axioms originalRawCupAt_cast_grade

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
