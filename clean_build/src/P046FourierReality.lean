import P046FourierYoung
import FourierWeightedReal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000

open MeasureTheory Filter FourierTransform
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier
open P038.FourierWeightedReal

namespace P046.FourierReality

theorem coefficientConjugate_involutive (r : ℕ) (v : ComplexCoefficient r) :
    coefficientConjugate r (coefficientConjugate r v) = v := by
  ext j
  simp only [coefficientConjugate_apply, star_star]

/-- Conjugation and literal Haar reflection preserve the original kernel integral. -/
theorem kernelApply_sector (d r t : ℕ)
    (K : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v))
    (v : NativeE d → ComplexCoefficient r)
    (hv : (fun η => coefficientConjugate r (v (-η))) =ᵐ[volume] v)
    (ξ : NativeE d) :
    coefficientConjugate t (FourierYoung.kernelApply K v (-ξ)) =
      FourierYoung.kernelApply K v ξ := by
  unfold FourierYoung.kernelApply
  rw [coefficientConjugate_integral]
  calc
    _ = ∫ η, coefficientConjugate t (K (-ξ) (-η) (v (-η))) :=
      (integral_neg_eq_self
        (fun η => coefficientConjugate t (K (-ξ) η (v η))) volume).symm
    _ = ∫ η, K ξ η (coefficientConjugate r (v (-η))) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro η
      have hc := congrArg (coefficientConjugate t)
        (hcov ξ η (coefficientConjugate r (v (-η))))
      simpa only [coefficientConjugate_involutive] using hc
    _ = _ := integral_congr_ae (hv.mono fun η hη => congrArg (K ξ η) hη)

/-- The bounded L2 kernel acts on the exact E08 fixed real spectrum. -/
theorem kernelCLM_sector (d r t : ℕ)
    (K : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v))
    (v : realSpectrum d r) :
    FourierYoung.kernelCLM K hK h h0 hh hbound v.val ∈ realSpectrum d t := by
  let w := FourierYoung.kernelCLM K hK h h0 hh hbound v.val
  have hw := FourierYoung.kernelCLM_apply_ae K hK h h0 hh hbound v.val
  have hneg := (modelReflection d).measurePreserving.quasiMeasurePreserving.ae hw
  change coefficientConjugateL2 d t (reflectionL2 d t w) = w
  apply Lp.ext
  filter_upwards [sector_operator_ae d t w, hw, hneg] with ξ hOp hW hN
  change w (-ξ) = FourierYoung.kernelApply K v.val (-ξ) at hN
  calc
    _ = coefficientConjugate t (w (-ξ)) := hOp
    _ = coefficientConjugate t (FourierYoung.kernelApply K v.val (-ξ)) :=
      congrArg (coefficientConjugate t) hN
    _ = FourierYoung.kernelApply K v.val ξ :=
      kernelApply_sector d r t K hcov v.val (sector_fixed_ae d r v) ξ
    _ = _ := hW.symm

def realKernelCLM (d r t : ℕ)
    (K : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v)) :
    realSpectrum d r →L[ℝ] realSpectrum d t :=
  (((FourierYoung.kernelCLM K hK h h0 hh hbound).restrictScalars ℝ).domRestrict
    (realSpectrum d r)).codRestrict (realSpectrum d t)
      (kernelCLM_sector d r t K hK h h0 hh hbound hcov)

theorem realKernelCLM_apply (d r t : ℕ)
    (K : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v))
    (v : realSpectrum d r) :
    (realKernelCLM d r t K hK h h0 hh hbound hcov v).val =
      FourierYoung.kernelCLM K hK h h0 hh hbound v.val := rfl

theorem realKernelCLM_norm_le (d r t : ℕ)
    (K : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (h : NativeE d → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h volume)
    (hbound : ∀ ξ η, ‖K ξ η‖ ≤ h (ξ-η))
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v)) :
    ‖realKernelCLM d r t K hK h h0 hh hbound hcov‖ ≤ ∫ z, h z := by
  apply (realKernelCLM d r t K hK h h0 hh hbound hcov).opNorm_le_bound
    (integral_nonneg h0)
  intro v
  change ‖FourierYoung.kernelCLM K hK h h0 hh hbound v.val‖ ≤ _
  exact FourierYoung.kernelToLp_norm_le K hK h h0 hh hbound v.val

/-- Real even weights preserve the same conjugate-reflection covariance. -/
theorem real_weighted_covariance (d r t : ℕ)
    (K : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hcov : ∀ ξ η v,
      K (-ξ) (-η) (coefficientConjugate r v) = coefficientConjugate t (K ξ η v))
    (b c : NativeE d → ℝ) (hb : ∀ ξ, b (-ξ) = b ξ) (hc : ∀ η, c (-η) = c η)
    (ξ η : NativeE d) (v : ComplexCoefficient r) :
    ((b (-ξ) * c (-η)) • K (-ξ) (-η)) (coefficientConjugate r v) =
      coefficientConjugate t (((b ξ * c η) • K ξ η) v) := by
  simp only [ContinuousLinearMap.smul_apply, hb, hc, hcov, map_smul]

theorem complex_fourier_apply (d r t : ℕ)
    (f : NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (hf : Integrable f volume) (ξ : NativeE d) (v : ComplexCoefficient r) :
    (𝓕 f ξ) v = 𝓕 (fun x => f x v) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply]
  · rfl
  · exact (Real.fourierIntegral_convergent_iff ξ).mpr hf

/-- Fourier in the spatial variable of a real symbol has exactly the required
simultaneous frequency reflection; the Fourier convention is the fixed E08 one. -/
theorem symbol_fourier_covariance (d r t : ℕ)
    (a : NativeE d → NativeE d → ComplexCoefficient r →L[ℂ] ComplexCoefficient t)
    (ha : ∀ η, Integrable (fun x => a x η) volume)
    (hreal : ∀ x η v,
      a x (-η) (coefficientConjugate r v) = coefficientConjugate t (a x η v))
    (ξ η : NativeE d) (v : ComplexCoefficient r) :
    (𝓕 (fun x => a x (-η)) ((-ξ)-(-η))) (coefficientConjugate r v) =
      coefficientConjugate t ((𝓕 (fun x => a x η) (ξ-η)) v) := by
  rw [complex_fourier_apply d r t _ (ha (-η)), complex_fourier_apply d r t _ (ha η)]
  have heq : (fun x => a x (-η) (coefficientConjugate r v)) =
      (fun x => coefficientConjugate t (a x η v)) := funext fun x => hreal x η v
  rw [heq, coefficientConjugate_fourier]
  have hneg : -((-ξ)-(-η)) = ξ-η := by abel
  rw [hneg]

end P046.FourierReality
