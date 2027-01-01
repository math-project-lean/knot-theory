import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08RealRange
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

def complexifySchwartz (d r : ℕ) :
    SchwartzMap (NativeE d) (NativeE r) →L[ℝ]
      SchwartzMap (NativeE d) (ComplexCoefficient r) :=
  SchwartzMap.postcompCLM (coefficientComplexify r).toContinuousLinearMap

theorem complexifySchwartz_toLp (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    complexifyL2 d r (f.toLp 2 volume) = (complexifySchwartz d r f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(coefficientComplexify r).toContinuousLinearMap.coeFn_compLpL
    (f.toLp 2 volume), f.coeFn_toLp 2 volume,
    (complexifySchwartz d r f).coeFn_toLp 2 volume] with x hx hy hz
  change complexifyL2 d r (f.toLp 2 volume) x =
    coefficientComplexify r ((f.toLp 2 volume) x) at hx
  rw [hx, hy, hz]
  rfl

/-- The actual stock Fourier convention is consumed on the same finite real
Schwartz coefficient field, not on an assumed Schwartz representative of an
arbitrary L2 function. -/
theorem realCoefficientFourier_schwartz (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoefficientFourier d r (f.toLp 2 volume) =
      (FourierTransform.fourier (complexifySchwartz d r f)).toLp 2 volume := by
  change FourierTransform.fourier (complexifyL2 d r (f.toLp 2 volume)) = _
  rw [complexifySchwartz_toLp]
  exact SchwartzMap.toLp_fourier_eq _

theorem realCoefficientFourier_schwartz_inverse (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoefficientFourierInverse d r
      ((FourierTransform.fourier (complexifySchwartz d r f)).toLp 2 volume) =
        f.toLp 2 volume := by
  rw [← realCoefficientFourier_schwartz]
  exact realCoefficientFourier_leftInverse d r _

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.complexifySchwartz_toLp
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_schwartz
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_schwartz_inverse
