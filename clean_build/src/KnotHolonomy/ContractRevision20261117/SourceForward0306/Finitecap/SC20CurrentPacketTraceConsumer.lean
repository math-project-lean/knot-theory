import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20CurrentCarrierPacket
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20RepresentedTraceFaces
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "A" => actualSC20Current x d n hn
local notation "P" => (A).smoothRelative

/-- The current packet uses the exact already-checked geometric trace input, not
a new merely isomorphic smooth chain model. -/
theorem currentSmoothPair_eq_tracePair : P = SC20Review.P x d n hn := rfl

/-- On the actual pre-quotient simplex summand first apply the current packet's
boundary projection and comparison. The result in the excision double is also
the original geometric trace, for arbitrary degenerate or nondegenerate s. -/
theorem currentRepresentedTrace (k : ℕ) (s : (P).right _⦋k⦌) :
    (P).right.ιChainComplex s ≫ ((P).chainComplexπ rationalCoeff).f k ≫
      ((A).relativeComparison).f k ≫ (firstCopyRelativeChain x d n hn).f k =
    (capSingular x d n).ιChainComplex
        ((filledSmoothBoundaryInclusion x d n hn).right.app _ s) ≫
      ((capRel x d n hn).chainComplexπ rationalCoeff).f k ≫
      (firstCopyRelativeChain x d n hn).f k := by
  have h := SC20Review.representedTrace x d n hn k s
  unfold SC20Review.toDouble at h
  simp only [HomologicalComplex.comp_f] at h
  exact h

#print axioms currentSmoothPair_eq_tracePair
#print axioms currentRepresentedTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
