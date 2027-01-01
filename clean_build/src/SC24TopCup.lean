import SC24NativeShuffle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22

theorem topDegreeEq (p : Fin 5) : p.val+(4-p.val) = 4 := by omega

def topAbsoluteCup (S : SSet.{0}) (p : Fin 5)
    (A : Cochain S p.val) (B : Cochain S (4-p.val)) : Cochain S 4 :=
  cochainOfValues S 4 (fun s => simplexValue S p.val A (topFront S p s) *
    simplexValue S (4-p.val) B (topBack S p s))

theorem topAbsoluteCup_original (S : SSet.{0}) (p : Fin 5)
    (A : Cochain S p.val) (B : Cochain S (4-p.val)) :
    topAbsoluteCup S p A B = (topDegreeEq p) ▸ awCup S p.val (4-p.val) A B := by
  fin_cases p <;> rfl

theorem topAbsoluteCup_simplex (S : SSet.{0}) (p : Fin 5)
    (A : Cochain S p.val) (B : Cochain S (4-p.val)) (s : S _⦋4⦌) :
    simplexValue S 4 (topAbsoluteCup S p A B) s =
      simplexValue S p.val A (topFront S p s) * simplexValue S (4-p.val) B (topBack S p s) :=
  cochainOfValues_generator S 4 _ s

def topRelativeCup (P : SSetPair.{0}) (p : Fin 5)
    (A : RelativeCochain P p.val) (B : Cochain P.right (4-p.val)) : RelativeCochain P 4 :=
  (topDegreeEq p) ▸ relativeAWCup P p.val (4-p.val) A B

theorem topRelativeCup_forget (P : SSetPair.{0}) (p : Fin 5)
    (A : RelativeCochain P p.val) (B : Cochain P.right (4-p.val)) :
    relativeForget P 4 (topRelativeCup P p A B) =
      topAbsoluteCup P.right p (relativeForget P p.val A) B := by
  fin_cases p
  · exact relativeAWCup_forget P 0 4 A B
  · exact relativeAWCup_forget P 1 3 A B
  · exact relativeAWCup_forget P 2 2 A B
  · exact relativeAWCup_forget P 3 1 A B
  · exact relativeAWCup_forget P 4 0 A B

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
