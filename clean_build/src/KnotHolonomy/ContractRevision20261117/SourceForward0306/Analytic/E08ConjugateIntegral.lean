import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08ConjugateCoefficients
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08Schwartz
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

def coefficientConjugate (r : ℕ) : ComplexCoefficient r →L[ℝ] ComplexCoefficient r :=
  (2 : ℝ) • ((coefficientComplexify r).toContinuousLinearMap.comp
    (coefficientRealPart r)) - ContinuousLinearMap.id ℝ _

theorem coefficientConjugate_apply (r : ℕ) (z : ComplexCoefficient r) (j : Fin r) :
    coefficientConjugate r z j = star (z j) :=
  coefficient_conjugate_coordinates r z j

theorem coefficientConjugate_norm (r : ℕ) (z : ComplexCoefficient r) :
    ‖coefficientConjugate r z‖ = ‖z‖ := by
  have hs : ‖coefficientConjugate r z‖^2 = ‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change ‖coefficientConjugate r z j‖^2 = ‖z j‖^2
    rw [coefficientConjugate_apply, norm_star]
  nlinarith [norm_nonneg (coefficientConjugate r z), norm_nonneg z]

def coefficientConjugateIsometry (r : ℕ) :
    ComplexCoefficient r →ₗᵢ[ℝ] ComplexCoefficient r where
  toLinearMap := (coefficientConjugate r).toLinearMap
  norm_map' := coefficientConjugate_norm r

theorem coefficientConjugate_smul (r : ℕ) (a : ℂ) (z : ComplexCoefficient r) :
    coefficientConjugate r (a • z) = star a • coefficientConjugate r z := by
  ext j
  change coefficientConjugate r (a • z) j = star a * coefficientConjugate r z j
  rw [coefficientConjugate_apply, coefficientConjugate_apply]
  change star (a * z j) = star a * star (z j)
  simp

theorem coefficientConjugate_integral (d r : ℕ)
    (f : NativeE d → ComplexCoefficient r) :
    coefficientConjugate r (∫ x, f x) = ∫ x, coefficientConjugate r (f x) := by
  exact ((coefficientConjugate r).integral_comp_comm'
    (coefficientConjugateIsometry r).isometry.antilipschitz f).symm

/-- Literal Fourier conjugate-reflection identity in the original finite
coefficient model, using the actual negative-exponential Fourier integral. -/
theorem coefficientConjugate_fourier (d r : ℕ)
    (f : NativeE d → ComplexCoefficient r) (ξ : NativeE d) :
    FourierTransform.fourier (fun x => coefficientConjugate r (f x)) ξ =
      coefficientConjugate r (FourierTransform.fourier f (-ξ)) := by
  rw [Real.fourier_eq', Real.fourier_eq', coefficientConjugate_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [coefficientConjugate_smul]
  congr 1
  simp [inner_neg_right]
  rw [← Complex.exp_conj]
  congr 1
  simp
  left
  apply Complex.ext <;> norm_num

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.coefficientConjugate_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.coefficientConjugate_integral
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.coefficientConjugate_fourier
