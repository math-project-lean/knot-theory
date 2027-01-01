import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08RealSpectrum
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08RealDerivatives
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeIntegerFourierJets
open NativeEuclideanL2 NativeFiniteFourier

/-- Literal ordered coordinate directions of the same finite Euclidean chart. -/
def coordinateDirections (d n : ℕ) (a : Fin n → Fin d) : List (NativeE d) :=
  List.ofFn (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j))

/-- Actual finite derivative graph norm on the real Schwartz core. This is
the production core expression later compared to the polynomial Fourier
weight, not an assumed identification of a native Sobolev completion. -/
def realCoreJetNormSq (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Fin d,
    ‖(realOrderedSchwartzDerivative d r (coordinateDirections d n a) f).toLp 2 volume‖^2

def fourierCoreJetNormSq (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Fin d,
    ‖(orderedFourierMultiplier d r (coordinateDirections d n a)
      (FourierTransform.fourier (complexifySchwartz d r f))).toLp 2 volume‖^2

theorem actual_coordinate_derivative_norm (d r n : ℕ) (a : Fin n → Fin d)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    ‖(realOrderedSchwartzDerivative d r (coordinateDirections d n a) f).toLp 2 volume‖ =
      ‖(orderedFourierMultiplier d r (coordinateDirections d n a)
        (FourierTransform.fourier (complexifySchwartz d r f))).toLp 2 volume‖ := by
  rw [← realCoefficientFourier_orderedDerivatives]
  exact (realCoefficientFourier_norm d r _).symm

theorem realCoreJetNormSq_eq_fourier (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoreJetNormSq d r m f = fourierCoreJetNormSq d r m f := by
  unfold realCoreJetNormSq fourierCoreJetNormSq
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  rw [actual_coordinate_derivative_norm]

/-- The zero slot in the downstream Fourier graph calculation lies in the
proved real spectrum, and its inverse is the same original real L2 class. -/
theorem coreSpectrum_inverse (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    (realSpectrumFourier d r).symm ((realSpectrumFourier d r) (f.toLp 2 volume)) =
      f.toLp 2 volume :=
  (realSpectrumFourier d r).symm_apply_apply _

end NativeIntegerFourierJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.actual_coordinate_derivative_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.realCoreJetNormSq_eq_fourier
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.coreSpectrum_inverse
