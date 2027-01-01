import P046FiniteTranspose
import P046CompositionDistribution

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038.SignedFourier NativeFiniteFourier P038.FourierWeightedReal
open scoped InnerProductSpace

namespace P046.E27Input
open SymbolOperator

/-- The frozen original E27 incoming data. E23 supplies its weak differential
identity on the unchanged original test spaces, and E24 supplies the two
transposes of these exact same q and b. E25/E26 and E27's own regularity
argument are deliberately not fields of this upstream port. -/
structure Incoming (d r : ℕ) (s : ℤ) where
  q : FiniteSymbol d r r s
  b : FiniteSymbol d r r s
  main : Chart d r s →L[ℝ] Chart d r s
  testTranspose : SignedTests.Test d r →L[ℝ] SignedTests.Test d r
  composition : ∀ (u : Chart d r s) (g : SignedTests.Test d r),
    SignedTests.distribution d r (s+1) (q.operator u) (testTranspose g) =
      SignedTests.distribution d r s (main u) g +
      SignedTests.distribution d r (s+1) (b.operator u) g

/-- Actual consumption of both incoming edges constructs the same regularizing
term for E27; no H^(s+1) representative is assumed as input. -/
def Incoming.consume {d r : ℕ} {s : ℤ} (I : Incoming d r s)
    (f w : Chart d r s) : Chart d r (s+1) :=
  SymbolOperator.regularizingTerm d r r s I.q I.b f w

theorem Incoming.consume_E23 {d r : ℕ} {s : ℤ} (I : Incoming d r s)
    (u : Chart d r s) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (I.q.operator u) (I.testTranspose g) =
      SignedTests.distribution d r s (I.main u) g +
      SignedTests.distribution d r (s+1) (I.b.operator u) g := I.composition u g

theorem Incoming.consume_E24 {d r : ℕ} {s : ℤ} (I : Incoming d r s)
    (f w : Chart d r s) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (I.consume f w) g =
      Transpose.realPair d r s (-s) f
        (I.q.oppositeOperator (SignedTests.insertion d r (-s-1) g)) -
      Transpose.realPair d r s (-s) w
        (I.b.oppositeOperator (SignedTests.insertion d r (-s-1) g)) :=
  SymbolOperator.E24_to_E27_actual_call d r r s I.q I.b f w g

theorem Incoming.consume_bound {d r : ℕ} {s : ℤ} (I : Incoming d r s)
    (f w : Chart d r s) :
    ‖I.consume f w‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * ‖I.q.oppositeOperator‖ *
        inverseBound (-s-1) * forwardBound s) * ‖f‖ +
      (inverseBound (s+1) * forwardBound (-s) * ‖I.b.oppositeOperator‖ *
        inverseBound (-s-1) * forwardBound s) * ‖w‖ :=
  regularizingTerm_bound d r r s I.q.oppositeOperator I.b.oppositeOperator f w

end P046.E27Input
