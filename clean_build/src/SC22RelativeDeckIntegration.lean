import SC22DeckIntegration
import SC22DeckPairMap
import SC22RelativeLinearity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The actual positive deck acts on the original relative chain quotient. -/
def positiveRelativeChainMap :=
  SSetPair.chainComplexMap (positiveSmoothPairMap x d n hn) rationalCoeff

theorem positiveRelativeChainMap_quotient (k : ℕ) :
    (SSet.chainComplexMap (positiveSmoothMap x d n hn) rationalCoeff).f k ≫
      ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k =
    ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k ≫
      (positiveRelativeChainMap x d n hn).f k := by
  have h := congrArg (fun f => f.f k)
    (SSetPair.chainComplexπ_naturality rationalCoeff (positiveSmoothPairMap x d n hn))
  simpa only [HomologicalComplex.comp_f, positiveSmoothPairMap_right,
    positiveRelativeChainMap] using h

/-- Exact relative naturality, descended through SC20's actual quotient epi. -/
theorem relativeIntegration_positiveDeck (k : ℕ) (a : SC01.Erel x d n hn k) :
    relativeIntegration x d n hn k (positiveRelativePullback x d n hn k a) =
      (positiveRelativeChainMap x d n hn).f k ≫ relativeIntegration x d n hn k a := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f k)).mp
  rw [← Category.assoc, ← positiveRelativeChainMap_quotient, Category.assoc]
  change relativeForget _ k
      (relativeIntegration x d n hn k (positiveRelativePullback x d n hn k a)) =
    (SSet.chainComplexMap (positiveSmoothMap x d n hn) rationalCoeff).f k ≫
      relativeForget _ k (relativeIntegration x d n hn k a)
  rw [relativeIntegration_forget, relativeIntegration_forget]
  exact absoluteIntegration_positiveDeck x d n hn k a.val

#print axioms positiveRelativeChainMap
#print axioms positiveRelativeChainMap_quotient
#print axioms relativeIntegration_positiveDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
