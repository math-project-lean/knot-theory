import SC24OriginalCup

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem simplexValue_conjugate (S : SSet.{0}) (k : ℕ)
    (A : Cochain S k) (s : S _⦋k⦌) :
    simplexValue S k (conjugateCochain S k A) s = star (simplexValue S k A s) := rfl

theorem relativeForget_conjugate (P : SSetPair.{0}) (k : ℕ)
    (A : RelativeCochain P k) :
    relativeForget P k (conjugateRelativeCochain P k A) =
      conjugateCochain P.right k (relativeForget P k A) := by
  rfl

def firstAWCup (P : SSetPair.{0}) (p q : ℕ)
    (A : RelativeCochain P p) (B : Cochain P.right q) : RelativeCochain P (p+q) :=
  relativeAWCup P p q (conjugateRelativeCochain P p A) B

theorem relativeAWCup_simplex (P : SSetPair.{0}) (p q : ℕ)
    (A : RelativeCochain P p) (B : Cochain P.right q) (s : P.right _⦋p+q⦌) :
    (relativeAWCup P p q A B).hom
      (((P.chainComplexπ rationalCoeff).f (p+q)).hom
        ((P.right.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ)))) =
      simplexValue P.right p (relativeForget P p A) (front P.right p q s) *
        simplexValue P.right q B (back P.right p q s) := by
  change simplexValue P.right (p+q) (relativeForget P (p+q) (relativeAWCup P p q A B)) s = _
  rw [relativeAWCup_forget]
  exact awCup_simplex P.right p q _ _ s

theorem firstAWCup_simplex (P : SSetPair.{0}) (p q : ℕ)
    (A : RelativeCochain P p) (B : Cochain P.right q) (s : P.right _⦋p+q⦌) :
    (firstAWCup P p q A B).hom
      (((P.chainComplexπ rationalCoeff).f (p+q)).hom
        ((P.right.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ)))) =
      star (simplexValue P.right p (relativeForget P p A) (front P.right p q s)) *
        simplexValue P.right q B (back P.right p q s) := by
  rw [firstAWCup, relativeAWCup_simplex, relativeForget_conjugate, simplexValue_conjugate]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The two supplied original integration maps are used literally. -/
def firstIntegrationCup (p q : ℕ) (alpha : SC01.Erel x d n hn p)
    (beta : SC01.OmegaF x d n hn q) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) (p+q) :=
  firstAWCup (filledSmoothBoundaryPair x d n hn) p q
    (relativeIntegration x d n hn p alpha) (absoluteIntegration x d n hn q beta)

theorem firstIntegrationCup_conjugation (p q : ℕ) (alpha : SC01.Erel x d n hn p)
    (beta : SC01.OmegaF x d n hn q) :
    firstIntegrationCup x d n hn p q alpha beta =
      relativeAWCup (filledSmoothBoundaryPair x d n hn) p q
        (relativeIntegration x d n hn p (conjugateRelative x d n hn p alpha))
        (absoluteIntegration x d n hn q beta) := by
  unfold firstIntegrationCup firstAWCup
  rw [relativeIntegration_conjugation]

theorem firstIntegrationCup_simplex (p q : ℕ) (alpha : SC01.Erel x d n hn p)
    (beta : SC01.OmegaF x d n hn q)
    (s : (actualSmoothSingular x d n hn) _⦋p+q⦌) :
    (firstIntegrationCup x d n hn p q alpha beta).hom
      (relativeSimplexChain x d n hn (p+q) s) =
      star (simplexIntegral x d n hn p
        (front (actualSmoothSingular x d n hn) p q s).val
        (front (actualSmoothSingular x d n hn) p q s).property alpha.val) *
      simplexIntegral x d n hn q
        (back (actualSmoothSingular x d n hn) p q s).val
        (back (actualSmoothSingular x d n hn) p q s).property beta := by
  unfold firstIntegrationCup relativeSimplexChain absoluteSimplexChain
  erw [firstAWCup_simplex, relativeIntegration_forget]
  erw [show simplexValue (actualSmoothSingular x d n hn) p
      (absoluteIntegration x d n hn p alpha.val)
      (front (actualSmoothSingular x d n hn) p q s) = _ from
        absoluteIntegration_generator x d n hn p alpha.val _]
  erw [show simplexValue (actualSmoothSingular x d n hn) q
      (absoluteIntegration x d n hn q beta)
      (back (actualSmoothSingular x d n hn) p q s) = _ from
        absoluteIntegration_generator x d n hn q beta _]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
