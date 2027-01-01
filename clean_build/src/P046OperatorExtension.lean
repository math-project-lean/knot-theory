import P046SignedTests
import P046FourierDecay
import P046FourierReality
import P046FourierCoordinates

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

abbrev Symbol (d r t : ℕ) :=
  NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t

/-- Spatial Fourier transformation at the actual difference of frequencies. -/
def spatialKernel {d r t : ℕ} (a : Symbol d r t) (ξ η : NativeE d) :=
  𝓕 (fun x => a x η) (ξ-η)

/-- Exactly the weights for the gain s to s+1, without a sign restriction. -/
def weightedKernel {d r t : ℕ} (s : ℤ) (a : Symbol d r t) (ξ η : NativeE d) :=
  (FourierWeights.weight (s+1) ξ * FourierWeights.weight (-s) η) • spatialKernel a ξ η

theorem weight_continuous (d : ℕ) (s : ℤ) :
    Continuous (FourierWeights.weight s : NativeE d → ℝ) := by
  apply Continuous.zpow₀
  · exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  · intro x
    exact Or.inl (FourierWeights.bracket_pos x).ne'

theorem weight_even (d : ℕ) (s : ℤ) (ξ : NativeE d) :
    FourierWeights.weight s (-ξ) = FourierWeights.weight s ξ := by
  simp only [FourierWeights.weight, FourierWeights.bracket_neg]

theorem weightedKernel_continuous {d r t : ℕ} (s : ℤ) (a : Symbol d r t)
    (ha : Continuous (fun p : NativeE d × NativeE d => spatialKernel a p.1 p.2)) :
    Continuous (fun p : NativeE d × NativeE d => weightedKernel s a p.1 p.2) :=
  (((weight_continuous d (s+1)).comp continuous_fst).mul
    ((weight_continuous d (-s)).comp continuous_snd)).smul ha

theorem weightedKernel_covariance {d r t : ℕ} (s : ℤ) (a : Symbol d r t)
    (ha : ∀ η, Integrable (fun x => a x η) volume)
    (hreal : ∀ x η v,
      a x (-η) (coefficientConjugate r v) = coefficientConjugate t (a x η v))
    (ξ η : NativeE d) (v : ComplexCoefficient r) :
    weightedKernel s a (-ξ) (-η) (coefficientConjugate r v) =
      coefficientConjugate t (weightedKernel s a ξ η v) := by
  apply FourierReality.real_weighted_covariance d r t (spatialKernel a)
    (FourierReality.symbol_fourier_covariance d r t a ha hreal)
    (FourierWeights.weight (s+1)) (FourierWeights.weight (-s))
    (weight_even d (s+1)) (weight_even d (-s))

def kernelMajorant (d : ℕ) (s : ℤ) (A : ℝ) (ζ : NativeE d) : ℝ :=
  A * (2 : ℝ)^(s+1).natAbs * FourierWeights.bracket ζ ^ FourierWeights.decayOrder d s

theorem kernelMajorant_nonneg (d : ℕ) (s : ℤ) (A : ℝ) (hA : 0 ≤ A)
    (ζ : NativeE d) : 0 ≤ kernelMajorant d s A ζ := by
  unfold kernelMajorant
  exact mul_nonneg (mul_nonneg hA (by positivity))
    (zpow_pos (FourierWeights.bracket_pos _) _).le

theorem kernelMajorant_integrable (d : ℕ) (s : ℤ) (A : ℝ) :
    Integrable (kernelMajorant d s A) volume := by
  have hd : Module.finrank ℝ (NativeE d) = d := by simp [NativeE]
  have hi := FourierWeights.bracket_zpow_integrable
    (E := NativeE d) (μ := volume) (FourierWeights.decayOrder d s)
    (by rw [hd]; exact FourierWeights.decayOrder_lt_neg_dimension d s)
  exact hi.const_mul (A * 2^(s+1).natAbs)

theorem weightedKernel_bound {d r t : ℕ} (s : ℤ) (a : Symbol d r t)
    (A : ℝ) (hA : 0 ≤ A)
    (hdecay : ∀ ξ η, ‖spatialKernel a ξ η‖ ≤
      A * FourierWeights.bracket (ξ-η) ^ (-(2*FourierWeights.jetHalfOrder d s : ℕ) : ℤ) *
        FourierWeights.bracket η ^ (-1 : ℤ))
    (ξ η : NativeE d) :
    ‖weightedKernel s a ξ η‖ ≤ kernelMajorant d s A (ξ-η) := by
  rw [weightedKernel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (FourierWeights.weight_pos _ _) (FourierWeights.weight_pos _ _))]
  have h := FourierWeights.weighted_kernel_bound s (FourierWeights.jetHalfOrder d s)
    ξ η A ‖spatialKernel a ξ η‖ hA (hdecay ξ η)
  simpa only [kernelMajorant, FourierWeights.decayOrder, mul_assoc, mul_left_comm, mul_comm] using h

/-- Transport a proved real-sector operator through the literal signed
completion/dual family. Both endpoint signs are handled by its existing charts. -/
def ofCoordinates (d r t : ℕ) (s : ℤ)
    (K : realSpectrum d r →L[ℝ] realSpectrum d t) :
    Chart d r s →L[ℝ] Chart d t (s+1) :=
  (coordinates d t (s+1)).symm.toContinuousLinearMap.comp
    (K.comp (coordinates d r s).toContinuousLinearMap)

@[simp] theorem ofCoordinates_coordinates (d r t : ℕ) (s : ℤ)
    (K : realSpectrum d r →L[ℝ] realSpectrum d t) (u : Chart d r s) :
    coordinates d t (s+1) (ofCoordinates d r t s K u) = K (coordinates d r s u) :=
  (coordinates d t (s+1)).apply_symm_apply _

theorem ofCoordinates_bound (d r t : ℕ) (s : ℤ)
    (K : realSpectrum d r →L[ℝ] realSpectrum d t) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ z, ‖K z‖ ≤ B * ‖z‖) (u : Chart d r s) :
    ‖ofCoordinates d r t s K u‖ ≤
      (inverseBound (s+1) * B * forwardBound s) * ‖u‖ := by
  calc
    _ ≤ inverseBound (s+1) * ‖K (coordinates d r s u)‖ := by
      simpa only [ofCoordinates_coordinates] using
        (coordinate_bounds d t (s+1) (ofCoordinates d r t s K u)).2
    _ ≤ inverseBound (s+1) * (B * ‖coordinates d r s u‖) :=
      mul_le_mul_of_nonneg_left (hK _) (inverseBound_nonneg _)
    _ ≤ inverseBound (s+1) * (B * (forwardBound s * ‖u‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (coordinate_bounds d r s u).1 hB)
        (inverseBound_nonneg _)
    _ = _ := by ring

theorem ofCoordinates_opNorm (d r t : ℕ) (s : ℤ)
    (K : realSpectrum d r →L[ℝ] realSpectrum d t) :
    ‖ofCoordinates d r t s K‖ ≤ inverseBound (s+1) * ‖K‖ * forwardBound s := by
  apply (ofCoordinates d r t s K).opNorm_le_bound
    (mul_nonneg (mul_nonneg (inverseBound_nonneg (s+1)) (norm_nonneg K)) (forwardBound_nonneg s))
  exact ofCoordinates_bound d r t s K ‖K‖ (norm_nonneg K) K.le_opNorm

/-- This equality evaluates on the original real Schwartz tests, with the
negative-weight coordinate already identified with the original distribution. -/
theorem ofCoordinates_original_test (d r t : ℕ) (s : ℤ)
    (K : realSpectrum d r →L[ℝ] realSpectrum d t)
    (f : SignedTests.Test d r) (g : SignedTests.Test d t) :
    SignedTests.distribution d t (s+1)
      (ofCoordinates d r t s K (SignedTests.insertion d r s f)) g =
      inner ℝ (K (SignedTests.testCoordinates d r s f))
        (SignedTests.testCoordinates d t (-(s+1)) g) := by
  rw [SignedTests.distribution_apply, ofCoordinates_coordinates, SignedTests.insertion_coordinates]

theorem extension_unique (d r t : ℕ) (s : ℤ)
    (T U : Chart d r s →L[ℝ] Chart d t (s+1))
    (htest : ∀ f : SignedTests.Test d r,
      T (SignedTests.insertion d r s f) = U (SignedTests.insertion d r s f)) : T = U := by
  apply ContinuousLinearMap.ext
  exact congrFun ((SignedTests.insertion_dense d r s).equalizer T.continuous U.continuous
    (funext htest))

def ofKernel (d r t : ℕ) (s : ℤ)
    (K : Symbol d r t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v)) :
    Chart d r s →L[ℝ] Chart d t (s+1) :=
  ofCoordinates d r t s (FourierReality.realKernelCLM d r t K hK h h0 hh hbound hcov)

theorem ofKernel_bound (d r t : ℕ) (s : ℤ)
    (K : Symbol d r t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v))
    (u : Chart d r s) :
    ‖ofKernel d r t s K hK h h0 hh hbound hcov u‖ ≤
      (inverseBound (s+1) * (∫ z, h z) * forwardBound s) * ‖u‖ := by
  apply ofCoordinates_bound d r t s _ _ (integral_nonneg h0)
  intro z
  exact (ContinuousLinearMap.le_opNorm _ z).trans
    (mul_le_mul_of_nonneg_right
      (FourierReality.realKernelCLM_norm_le d r t K hK h h0 hh hbound hcov) (norm_nonneg _))

theorem ofKernel_coordinate_ae (d r t : ℕ) (s : ℤ)
    (K : Symbol d r t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v))
    (u : Chart d r s) :
    (fun ξ => (coordinates d t (s+1) (ofKernel d r t s K hK h h0 hh hbound hcov u)).val ξ)
      =ᵐ[volume] (fun ξ => ∫ η, K ξ η ((coordinates d r s u).val η)) := by
  simp only [ofKernel, ofCoordinates_coordinates, FourierReality.realKernelCLM_apply]
  exact FourierYoung.kernelCLM_apply_ae K hK h h0 hh hbound _

end P046.SymbolOperator
