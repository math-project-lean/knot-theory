import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08Schwartz
import Mathlib.Analysis.Fourier.FourierTransformDeriv
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

/-- Actual ordered derivatives of the complexified real coefficient Schwartz
field. This does not assert a derivative for an arbitrary L2 representative. -/
def orderedSchwartzDerivative (d r : ℕ) :
    List (NativeE d) → SchwartzMap (NativeE d) (ComplexCoefficient r) →
      SchwartzMap (NativeE d) (ComplexCoefficient r)
  | [], f => f
  | v :: vs, f => LineDeriv.lineDerivOp v (orderedSchwartzDerivative d r vs f)

/-- Literal installed Fourier multiplier: positive 2πi for the Fourier
transform with negative exponential kernel. -/
def orderedFourierMultiplier (d r : ℕ) :
    List (NativeE d) → SchwartzMap (NativeE d) (ComplexCoefficient r) →
      SchwartzMap (NativeE d) (ComplexCoefficient r)
  | [], f => f
  | v :: vs, f => (2 * (Real.pi : ℂ) * Complex.I) •
      (SchwartzMap.smulLeftCLM (ComplexCoefficient r) (fun x => inner ℝ x v))
        (orderedFourierMultiplier d r vs f)

theorem orderedSchwartzDerivative_fourier (d r : ℕ) (vs : List (NativeE d))
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    FourierTransform.fourier (orderedSchwartzDerivative d r vs f) =
      orderedFourierMultiplier d r vs (FourierTransform.fourier f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [orderedSchwartzDerivative, orderedFourierMultiplier,
      SchwartzMap.fourier_lineDerivOp_eq, ih]

theorem realSchwartz_ordered_derivative_fourierL2 (d r : ℕ)
    (vs : List (NativeE d)) (f : SchwartzMap (NativeE d) (NativeE r)) :
    finiteComplexFourier d r
      ((orderedSchwartzDerivative d r vs (complexifySchwartz d r f)).toLp 2 volume) =
      (orderedFourierMultiplier d r vs
        (FourierTransform.fourier (complexifySchwartz d r f))).toLp 2 volume := by
  change FourierTransform.fourier
    ((orderedSchwartzDerivative d r vs (complexifySchwartz d r f)).toLp 2 volume) = _
  rw [SchwartzMap.toLp_fourier_eq, orderedSchwartzDerivative_fourier]

theorem realSchwartz_ordered_derivative_parseval (d r : ℕ)
    (vs : List (NativeE d)) (f : SchwartzMap (NativeE d) (NativeE r)) :
    ‖(orderedSchwartzDerivative d r vs (complexifySchwartz d r f)).toLp 2 volume‖ =
      ‖(orderedFourierMultiplier d r vs
        (FourierTransform.fourier (complexifySchwartz d r f))).toLp 2 volume‖ := by
  rw [← realSchwartz_ordered_derivative_fourierL2]
  exact ((finiteComplexFourier d r).norm_map _).symm

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.orderedSchwartzDerivative_fourier
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realSchwartz_ordered_derivative_fourierL2
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realSchwartz_ordered_derivative_parseval
