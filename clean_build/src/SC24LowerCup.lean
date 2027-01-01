import SC24LowerNativeShuffle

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

theorem lowerDegreeEq (l : LowerSplit) : l.left+l.right = l.degree := LowerSplit.sum_eq l

def lowerAbsoluteCup (S : SSet.{0}) (l : LowerSplit)
    (A : Cochain S l.left) (B : Cochain S l.right) : Cochain S l.degree :=
  cochainOfValues S l.degree (fun s => simplexValue S l.left A (lowerFront S l s) *
    simplexValue S l.right B (lowerBack S l s))

theorem lowerAbsoluteCup_original (S : SSet.{0}) (l : LowerSplit)
    (A : Cochain S l.left) (B : Cochain S l.right) :
    lowerAbsoluteCup S l A B = (lowerDegreeEq l) ▸ awCup S l.left l.right A B := by
  cases l <;> rfl

theorem lowerAbsoluteCup_simplex (S : SSet.{0}) (l : LowerSplit)
    (A : Cochain S l.left) (B : Cochain S l.right) (s : S _⦋l.degree⦌) :
    simplexValue S l.degree (lowerAbsoluteCup S l A B) s =
      simplexValue S l.left A (lowerFront S l s) * simplexValue S l.right B (lowerBack S l s) :=
  cochainOfValues_generator S l.degree _ s

def lowerRelativeCup (P : SSetPair.{0}) (l : LowerSplit)
    (A : RelativeCochain P l.left) (B : Cochain P.right l.right) : RelativeCochain P l.degree :=
  (lowerDegreeEq l) ▸ relativeAWCup P l.left l.right A B

theorem lowerRelativeCup_forget (P : SSetPair.{0}) (l : LowerSplit)
    (A : RelativeCochain P l.left) (B : Cochain P.right l.right) :
    relativeForget P l.degree (lowerRelativeCup P l A B) =
      lowerAbsoluteCup P.right l (relativeForget P l.left A) B := by
  cases l
  · exact relativeAWCup_forget P 0 1 A B
  · exact relativeAWCup_forget P 1 0 A B
  · exact relativeAWCup_forget P 0 2 A B
  · exact relativeAWCup_forget P 1 1 A B
  · exact relativeAWCup_forget P 2 0 A B
  · exact relativeAWCup_forget P 0 3 A B
  · exact relativeAWCup_forget P 1 2 A B
  · exact relativeAWCup_forget P 2 1 A B
  · exact relativeAWCup_forget P 3 0 A B

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
