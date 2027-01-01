import P046OperatorExtension
import P046FourierKernel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.FourierWeightedReal P038.NegativeFourierDual P038.SignedFourier

namespace P046.SymbolOperator

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- A finite budget of the spatial symbol estimates supplied by E18.
No Fourier-kernel bound, ellipticity, or desired operator estimate is assumed. -/
structure FiniteSymbol (d r t : ℕ) (s : ℤ) where
  value : Symbol d r t
  carrier : Set (NativeE d)
  compact : IsCompact carrier
  continuous : Continuous (fun p : NativeE d × NativeE d => value p.1 p.2)
  smooth : ∀ η, ContDiff ℝ (2*FourierWeights.jetHalfOrder d s) (fun x => value x η)
  support : ∀ η, tsupport (fun x => value x η) ⊆ carrier
  bound : ℝ
  nonneg : 0 ≤ bound
  jets : ∀ η n, n ≤ 2*FourierWeights.jetHalfOrder d s → ∀ x ∈ carrier,
    ‖iteratedFDeriv ℝ n (fun y => value y η) x‖ ≤
      bound * FourierWeights.bracket η ^ (-1 : ℤ)
  reality : ∀ x η v, value x (-η) (coefficientConjugate r v) =
    coefficientConjugate t (value x η v)

namespace FiniteSymbol

variable {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s)

def fourierBound : ℝ :=
  (2 : ℝ)^(FourierWeights.jetHalfOrder d s) * 2^(2*FourierWeights.jetHalfOrder d s) *
    (2*FourierWeights.jetHalfOrder d s+1 : ℕ) * a.bound * volume.real a.carrier

theorem fourierBound_nonneg : 0 ≤ a.fourierBound := by
  unfold fourierBound
  have hB := a.nonneg
  positivity

theorem fourier_decay (ξ η : NativeE d) :
    ‖spatialKernel a.value ξ η‖ ≤
      a.fourierBound *
        FourierWeights.bracket (ξ-η) ^ (-(2*FourierWeights.jetHalfOrder d s : ℕ) : ℤ) *
          FourierWeights.bracket η ^ (-1 : ℤ) :=
  FourierDecay.compact_order_minus_one_decay (FourierWeights.jetHalfOrder d s)
    (fun x => a.value x η) a.carrier (a.smooth η) a.compact (a.support η)
    η (ξ-η) a.bound a.nonneg (a.jets η)

theorem spatial_integrable (η : NativeE d) : Integrable (fun x => a.value x η) :=
  FourierKernel.spatial_integrable a.value a.continuous a.carrier a.compact a.support η

theorem kernel_continuous :
    Continuous (fun p : NativeE d × NativeE d => weightedKernel s a.value p.1 p.2) :=
  weightedKernel_continuous s a.value
    (FourierKernel.continuous_fourierKernel a.value a.continuous a.carrier a.compact a.support)

theorem kernel_bound (ξ η : NativeE d) :
    ‖weightedKernel s a.value ξ η‖ ≤ kernelMajorant d s a.fourierBound (ξ-η) :=
  weightedKernel_bound s a.value a.fourierBound a.fourierBound_nonneg a.fourier_decay ξ η

theorem kernel_covariance (ξ η : NativeE d) (v : ComplexCoefficient r) :
    weightedKernel s a.value (-ξ) (-η) (coefficientConjugate r v) =
      coefficientConjugate t (weightedKernel s a.value ξ η v) :=
  weightedKernel_covariance s a.value a.spatial_integrable a.reality ξ η v

/-- The actual bounded integral operator in the exact E08 real sector. -/
def spectrumOperator : realSpectrum d r →L[ℝ] realSpectrum d t :=
  FourierReality.realKernelCLM d r t (weightedKernel s a.value) a.kernel_continuous
    (kernelMajorant d s a.fourierBound)
    (kernelMajorant_nonneg d s a.fourierBound a.fourierBound_nonneg)
    (kernelMajorant_integrable d s a.fourierBound) a.kernel_bound a.kernel_covariance

/-- E22 on the literal original signed graph completions and negative duals. -/
def operator : Chart d r s →L[ℝ] Chart d t (s+1) :=
  ofCoordinates d r t s a.spectrumOperator

def normBound : ℝ :=
  inverseBound (s+1) * (∫ ζ, kernelMajorant d s a.fourierBound ζ) * forwardBound s

theorem operator_bound (u : Chart d r s) : ‖a.operator u‖ ≤ a.normBound * ‖u‖ :=
  ofKernel_bound d r t s (weightedKernel s a.value) a.kernel_continuous
    (kernelMajorant d s a.fourierBound)
    (kernelMajorant_nonneg d s a.fourierBound a.fourierBound_nonneg)
    (kernelMajorant_integrable d s a.fourierBound) a.kernel_bound a.kernel_covariance u

theorem operator_coordinate_ae (u : Chart d r s) :
    (fun ξ => (coordinates d t (s+1) (a.operator u)).val ξ) =ᵐ[volume]
      (fun ξ => ∫ η, weightedKernel s a.value ξ η ((coordinates d r s u).val η)) :=
  ofKernel_coordinate_ae d r t s (weightedKernel s a.value) a.kernel_continuous
    (kernelMajorant d s a.fourierBound)
    (kernelMajorant_nonneg d s a.fourierBound a.fourierBound_nonneg)
    (kernelMajorant_integrable d s a.fourierBound) a.kernel_bound a.kernel_covariance u

theorem operator_original_test (f : SignedTests.Test d r) (g : SignedTests.Test d t) :
    SignedTests.distribution d t (s+1) (a.operator (SignedTests.insertion d r s f)) g =
      inner ℝ (a.spectrumOperator (SignedTests.testCoordinates d r s f))
        (SignedTests.testCoordinates d t (-(s+1)) g) :=
  ofCoordinates_original_test d r t s a.spectrumOperator f g

end FiniteSymbol
end P046.SymbolOperator
