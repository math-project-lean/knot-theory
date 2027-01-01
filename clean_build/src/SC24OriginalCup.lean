import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC22
import P029SC28ComplexAW

/-! The original Alexander–Whitney product on the actual unnormalized
rational smooth/admissible simplex complex, with complex values.  The
front and back are the existing original DG01 affine face operators. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 DG01 DG01.RationalCap

def simplexValue (S : SSet.{0}) (k : ℕ) (A : Cochain S k)
    (s : S _⦋k⦌) : ℂ :=
  A.hom ((S.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ)))

def front (S : SSet.{0}) (p q : ℕ) (s : S _⦋p+q⦌) : S _⦋p⦌ :=
  S.map (awFront p q).op s

def back (S : SSet.{0}) (p q : ℕ) (s : S _⦋p+q⦌) : S _⦋q⦌ :=
  S.map (awBack p q).op s

def awCup (S : SSet.{0}) (p q : ℕ) (A : Cochain S p) (B : Cochain S q) :
    Cochain S (p+q) :=
  cochainOfValues S (p+q) (fun s =>
    simplexValue S p A (front S p q s) * simplexValue S q B (back S p q s))

theorem awCup_simplex (S : SSet.{0}) (p q : ℕ)
    (A : Cochain S p) (B : Cochain S q) (s : S _⦋p+q⦌) :
    simplexValue S (p+q) (awCup S p q A B) s =
      simplexValue S p A (front S p q s) * simplexValue S q B (back S p q s) := by
  exact cochainOfValues_generator S (p+q) _ s

theorem front_natural {S T : SSet.{0}} (f : S ⟶ T) (p q : ℕ)
    (s : S _⦋p+q⦌) :
    front T p q (f.app _ s) = f.app _ (front S p q s) := by
  exact ConcreteCategory.congr_hom (f.naturality (awFront p q).op).symm s

theorem back_natural {S T : SSet.{0}} (f : S ⟶ T) (p q : ℕ)
    (s : S _⦋p+q⦌) :
    back T p q (f.app _ s) = f.app _ (back S p q s) := by
  exact ConcreteCategory.congr_hom (f.naturality (awBack p q).op).symm s

theorem simplexValue_pullback {S T : SSet.{0}} (f : S ⟶ T) (k : ℕ)
    (A : Cochain T k) (s : S _⦋k⦌) :
    simplexValue S k (cochainPullback f k A) s = simplexValue T k A (f.app _ s) := by
  change (S.ιChainComplex s ≫ (SSet.chainComplexMap f rationalCoeff).f k ≫ A).hom
    (ULift.up (1 : ℚ)) = _
  rw [SSet.ι_chainComplexMap_f_assoc]
  rfl

theorem awCup_natural {S T : SSet.{0}} (f : S ⟶ T) (p q : ℕ)
    (A : Cochain T p) (B : Cochain T q) :
    cochainPullback f (p+q) (awCup T p q A B) =
      awCup S p q (cochainPullback f p A) (cochainPullback f q B) := by
  rw [awCup, cochainOfValues_natural, awCup]
  apply cochainOfValues_congr
  intro s
  rw [simplexValue_pullback, simplexValue_pullback, front_natural, back_natural]

theorem relativeValue_boundary_zero (P : SSetPair.{0}) (p : ℕ)
    (A : RelativeCochain P p) (s : P.left _⦋p⦌) :
    simplexValue P.right p (relativeForget P p A) (P.hom.app _ s) = 0 := by
  have he : (SSet.chainComplexMap P.hom rationalCoeff).f p ≫
      (P.chainComplexπ rationalCoeff).f p = 0 := by
    exact (P.cokernelCoforkChainComplexX rationalCoeff p).condition
  have hz : cochainPullback P.hom p (relativeForget P p A) = 0 := by
    change (SSet.chainComplexMap P.hom rationalCoeff).f p ≫
      ((P.chainComplexπ rationalCoeff).f p ≫ A) = 0
    rw [← Category.assoc, he, zero_comp]
  exact (simplexValue_pullback (S := P.left) (T := P.right) P.hom p
    (relativeForget P p A) s).symm.trans
    ((congrArg (fun C => simplexValue P.left p C s) hz).trans rfl)

def relativeAWCup (P : SSetPair.{0}) (p q : ℕ)
    (A : RelativeCochain P p) (B : Cochain P.right q) : RelativeCochain P (p+q) :=
  relativeDesc P (p+q) (awCup P.right p q (relativeForget P p A) B) (by
    apply cochainOfValues_boundary_zero
    intro s
    have hf := front_natural (S := P.left) (T := P.right) P.hom p q s
    have hz := relativeValue_boundary_zero P p A (front P.left p q s)
    exact (congrArg (fun t => simplexValue P.right p (relativeForget P p A) t *
      simplexValue P.right q B (back P.right p q (P.hom.app _ s))) hf).trans
        ((congrArg (fun z => z * simplexValue P.right q B
          (back P.right p q (P.hom.app _ s))) hz).trans (zero_mul _)))

theorem relativeAWCup_forget (P : SSetPair.{0}) (p q : ℕ)
    (A : RelativeCochain P p) (B : Cochain P.right q) :
    relativeForget P (p+q) (relativeAWCup P p q A B) =
      awCup P.right p q (relativeForget P p A) B :=
  relativeDesc_forget P (p+q) _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
