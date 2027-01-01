import P046FourierPairing
import P046FiniteSymbolBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier
open P038.FourierWeightedReal P038.SignedFourier

namespace P046.SymbolOperator

/-- E22's distribution is exactly the original integral evaluated on every
original real Schwartz test. This includes each independent sign at s and s+1. -/
theorem FiniteSymbol.operator_distribution_original {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (f : SignedTests.Test d r) (g : SignedTests.Test d t) :
    SignedTests.distribution d t (s+1) (a.operator (SignedTests.insertion d r s f)) g =
      (∫ x, inner ℂ (originalOp a.value f x) (complexTest d t g x)).re := by
  rw [a.operator_distribution_frequency]
  exact congrArg Complex.re (originalOp_pairing a.value a.continuous a.spatial_integrable
    a.spatialKernel_continuous a.bound a.fourierBound a.value_bound a.spatialKernel_bound f g)

/-- The same statement with the original I07 matrix operator literally in the
conclusion. No replacement matrix action or Fourier convention is introduced. -/
theorem FiniteSymbol.operator_distribution_I07 {d r : ℕ} {s : ℤ}
    (a : FiniteSymbol d r r s)
    (matrix : I07FourierCore.Point d → I07FourierCore.Point d → I07FourierCore.Mat r)
    (hvalue : a.value = fun x η => Composition.action r (matrix x η))
    (f : SignedTests.Test d r) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (a.operator (SignedTests.insertion d r s f)) g =
      (∫ x, inner ℂ (I07FourierCore.Op matrix (complexTest d r f) x)
        (complexTest d r g x)).re := by
  rw [a.operator_distribution_original,hvalue]
  simp only [originalOp_matrix]

/-- Density of the original tests and injectivity of their exact distribution
evaluations give uniqueness of the bounded extension. -/
theorem FiniteSymbol.operator_unique {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (T : Chart d r s →L[ℝ] Chart d t (s+1))
    (htest : ∀ (f : SignedTests.Test d r) (g : SignedTests.Test d t),
      SignedTests.distribution d t (s+1) (T (SignedTests.insertion d r s f)) g =
        (∫ x, inner ℂ (originalOp a.value f x) (complexTest d t g x)).re) : T = a.operator := by
  apply extension_unique d r t s
  intro f
  apply SignedTests.distribution_injective d t (s+1)
  ext g
  exact (htest f g).trans (a.operator_distribution_original f g).symm

/-- Changing the finite budget or the sign of the Sobolev presentation does
not change the original operator's distribution on the dense original tests. -/
theorem original_test_distribution_independent {d r t : ℕ} {s u : ℤ}
    (a : FiniteSymbol d r t s) (b : FiniteSymbol d r t u) (hab : a.value = b.value)
    (f : SignedTests.Test d r) :
    SignedTests.distribution d t (s+1) (a.operator (SignedTests.insertion d r s f)) =
      SignedTests.distribution d t (u+1) (b.operator (SignedTests.insertion d r u f)) := by
  ext g
  rw [a.operator_distribution_original,b.operator_distribution_original,hab]

theorem opposite_jet_budget (d : ℕ) (s : ℤ) :
    FourierWeights.jetHalfOrder d (-s-1) = FourierWeights.jetHalfOrder d s := by
  unfold FourierWeights.jetHalfOrder
  rw [show (-s-1)+1 = -s by ring, show -s-1 = -(s+1) by ring, Int.natAbs_neg,
    Int.natAbs_neg, max_comm]

/-- E24 uses the same finite coefficient budget at -s-1. -/
def FiniteSymbol.opposite {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) : FiniteSymbol d r t (-s-1) where
  value := a.value
  carrier := a.carrier
  compact := a.compact
  continuous := a.continuous
  smooth := by simpa only [opposite_jet_budget] using a.smooth
  support := a.support
  bound := a.bound
  nonneg := a.nonneg
  jets := by simpa only [opposite_jet_budget] using a.jets
  reality := a.reality

end P046.SymbolOperator
