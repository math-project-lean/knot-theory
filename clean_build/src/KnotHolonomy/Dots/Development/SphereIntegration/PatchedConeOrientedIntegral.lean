import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.ComplementStokes

/-! Exact oriented top-coefficient integration through the actual cone volume.
The native compact Stokes input is reused from the fresh CS construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold
open scoped ENNReal Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def patchedConeOrientedCoefficient (K : Representative) (nu : ℝ) (z₀ : Circle)
    (f : Complement K → V) (p : Complement K) : V :=
  (chartDensity (complementCoordinates K z₀ p) * patchedConeVolumeRatio K nu z₀ p)⁻¹ • f p

theorem patchedConeOrientedCoefficient_weighted (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (f : Complement K → V) (p : Complement K) :
    patchedConeVolumeRatio K nu z₀ p • patchedConeOrientedCoefficient K nu z₀ f p =
      orientedCoefficient z₀ f p := by
  simp only [patchedConeOrientedCoefficient, orientedCoefficient, smul_smul]
  congr 1
  field_simp [(chartDensity_pos (complementCoordinates K z₀ p)).ne',
    (patchedConeVolumeRatio_pos K hnu z₀ p).ne']

/-- Any genuinely integrable oriented coefficient transfers to actual cone-volume integration. -/
theorem patchedConeOrientedCoefficient_integral [CompleteSpace V] (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (f : Complement K → V)
    (hf : Integrable (orientedCoefficient z₀ f) (complementMeasure K)) :
    Integrable (patchedConeOrientedCoefficient K nu z₀ f) (patchedConeMeasure K nu) ∧
      (∫ p, patchedConeOrientedCoefficient K nu z₀ f p ∂patchedConeMeasure K nu) =
        ∫ p, orientedCoefficient z₀ f p ∂complementMeasure K := by
  have hi : Integrable (patchedConeOrientedCoefficient K nu z₀ f) (patchedConeMeasure K nu) := by
    rw [patchedConeMeasure_integrable_iff K hnu z₀]
    simpa only [patchedConeOrientedCoefficient_weighted K hnu] using hf
  refine ⟨hi, ?_⟩
  have h := (patchedConeMeasure_integral_of_integrable K hnu z₀ _ hi).2
  simpa only [patchedConeOrientedCoefficient_weighted K hnu] using h

/-- Ordinary cone-volume compact Stokes in genuine native coordinate directions. -/
theorem patchedCone_integral_coordinateDerivative_eq_zero [CompleteSpace V]
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) {f : Complement K → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (hs : HasCompactSupport f) (v : R3) :
    Integrable (patchedConeOrientedCoefficient K nu z₀ (complementDirectionalDerivative z₀ f v))
      (patchedConeMeasure K nu) ∧
    (∫ p, patchedConeOrientedCoefficient K nu z₀ (complementDirectionalDerivative z₀ f v) p
      ∂patchedConeMeasure K nu) = 0 := by
  obtain ⟨hi, he⟩ := integral_complementDirectionalDerivative_eq_zero z₀ hf hs v
  obtain ⟨hc, ht⟩ := patchedConeOrientedCoefficient_integral K hnu z₀ _ hi
  exact ⟨hc, ht.trans he⟩

end KnotHolonomy.Dots.Development.SphereIntegration
