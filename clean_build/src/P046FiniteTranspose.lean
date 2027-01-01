import P046OriginalDistribution
import P046TransposeE27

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

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- The same actual symbol is applied by E22 at -s-1, with the same finite
jet budget and the exact target index -s. -/
def FiniteSymbol.oppositeOperator {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) : Chart d r (-s-1) →L[ℝ] Chart d t (-s) :=
  (coordinates d t (-s)).symm.toContinuousLinearMap.comp
    (a.opposite.spectrumOperator.comp (coordinates d r (-s-1)).toContinuousLinearMap)

theorem FiniteSymbol.oppositeOperator_original {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (f : SignedTests.Test d r) (g : SignedTests.Test d t) :
    SignedTests.distribution d t (-s)
      (a.oppositeOperator (SignedTests.insertion d r (-s-1) f)) g =
        (∫ x, inner ℂ (originalOp a.value f x) (complexTest d t g x)).re := by
  have h := a.opposite.operator_distribution_original f g
  rw [a.opposite.operator_original_test] at h
  rw [show -((-s-1)+1) = s by omega] at h
  rw [SignedTests.distribution_apply]
  simp only [oppositeOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    SignedTests.insertion_coordinates, neg_neg]
  exact h

/-- E24, with the original source and target fibres reversed. There is no
compact-support condition on the output of this transpose. -/
def FiniteSymbol.transpose {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) : Chart d t s →L[ℝ] Chart d r (s+1) :=
  P046.Transpose.transpose d r t s a.oppositeOperator

theorem FiniteSymbol.transpose_original_duality {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (u : Chart d t s) (f : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (a.transpose u) f =
      P046.Transpose.realPair d t s (-s) u
        (a.oppositeOperator (SignedTests.insertion d r (-s-1) f)) :=
  P046.E27Input.transpose_original_distribution d r t s a.oppositeOperator u f

theorem FiniteSymbol.transpose_original_test {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (f : SignedTests.Test d t) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (a.transpose (SignedTests.insertion d t s f)) g =
      (∫ x, inner ℂ (originalOp a.value g x) (complexTest d t f x)).re := by
  rw [a.transpose_original_duality]
  have he : P046.Transpose.realPair d t s (-s) (SignedTests.insertion d t s f)
      (a.oppositeOperator (SignedTests.insertion d r (-s-1) g)) =
      SignedTests.distribution d t (-s)
        (a.oppositeOperator (SignedTests.insertion d r (-s-1) g)) f := by
    simp only [P046.Transpose.realPair, SignedTests.insertion_coordinates,
      SignedTests.distribution_apply, neg_neg]
  rw [he,a.oppositeOperator_original]

theorem FiniteSymbol.transpose_bound {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (u : Chart d t s) :
    ‖a.transpose u‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * ‖a.oppositeOperator‖ *
        inverseBound (-s-1) * forwardBound s) * ‖u‖ :=
  P046.Transpose.transpose_norm_bound d r t s a.oppositeOperator u

/-- Both E24 terms are obtained by actual E22 calls and supplied to the
frozen E27 receiving port with the same data and signs. -/
def regularizingTerm (d r t : ℕ) (s : ℤ)
    (q : FiniteSymbol d r t s) (b : FiniteSymbol d r r s)
    (f : Chart d t s) (w : Chart d r s) : Chart d r (s+1) :=
  P046.E27Input.regularizingTerm d r t s q.oppositeOperator b.oppositeOperator f w

theorem E24_to_E27_actual_call (d r t : ℕ) (s : ℤ)
    (q : FiniteSymbol d r t s) (b : FiniteSymbol d r r s)
    (f : Chart d t s) (w : Chart d r s) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (regularizingTerm d r t s q b f w) g =
      P046.Transpose.realPair d t s (-s) f
        (q.oppositeOperator (SignedTests.insertion d r (-s-1) g)) -
      P046.Transpose.realPair d r s (-s) w
        (b.oppositeOperator (SignedTests.insertion d r (-s-1) g)) :=
  P046.E27Input.regularizingTerm_real_test d r t s q.oppositeOperator b.oppositeOperator f w g

end P046.SymbolOperator
