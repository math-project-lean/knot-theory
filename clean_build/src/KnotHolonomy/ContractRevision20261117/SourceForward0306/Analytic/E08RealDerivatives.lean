import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08FiniteDerivatives
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

theorem complexifySchwartz_lineDeriv (d r : ℕ) (v : NativeE d)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    complexifySchwartz d r (LineDeriv.lineDerivOp v f) =
      LineDeriv.lineDerivOp v (complexifySchwartz d r f) := by
  ext x : 1
  change coefficientComplexify r ((LineDeriv.lineDerivOp v f) x) = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : DifferentiableAt ℝ (fun x => f x) x := by fun_prop
  have hc := (coefficientComplexify r).toContinuousLinearMap.hasFDerivAt.comp x
    hf.hasFDerivAt
  change coefficientComplexify r ((fderiv ℝ (fun x => f x) x) v) =
    (fderiv ℝ (fun y => coefficientComplexify r (f y)) x) v
  exact (congrArg (fun L : NativeE d →L[ℝ] ComplexCoefficient r => L v) hc.fderiv).symm

def realOrderedSchwartzDerivative (d r : ℕ) :
    List (NativeE d) → SchwartzMap (NativeE d) (NativeE r) →
      SchwartzMap (NativeE d) (NativeE r)
  | [], f => f
  | v :: vs, f => LineDeriv.lineDerivOp v (realOrderedSchwartzDerivative d r vs f)

theorem complexifySchwartz_orderedDerivatives (d r : ℕ)
    (vs : List (NativeE d)) (f : SchwartzMap (NativeE d) (NativeE r)) :
    complexifySchwartz d r (realOrderedSchwartzDerivative d r vs f) =
      orderedSchwartzDerivative d r vs (complexifySchwartz d r f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [realOrderedSchwartzDerivative, orderedSchwartzDerivative,
      complexifySchwartz_lineDeriv, ih]

/-- Literal real coefficient finite derivatives, not an arbitrary complex jet
presentation: actual j commutes with each derivative before Plancherel. -/
theorem realCoefficientFourier_orderedDerivatives (d r : ℕ)
    (vs : List (NativeE d)) (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoefficientFourier d r ((realOrderedSchwartzDerivative d r vs f).toLp 2 volume) =
      (orderedFourierMultiplier d r vs
        (FourierTransform.fourier (complexifySchwartz d r f))).toLp 2 volume := by
  rw [realCoefficientFourier_schwartz, complexifySchwartz_orderedDerivatives,
    orderedSchwartzDerivative_fourier]

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.complexifySchwartz_lineDeriv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.complexifySchwartz_orderedDerivatives
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_orderedDerivatives
