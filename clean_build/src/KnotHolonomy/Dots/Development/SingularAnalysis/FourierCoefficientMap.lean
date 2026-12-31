import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSchwartzCore

/-!
# Actual Fourier and L² compatibility with Hilbert coefficient maps

All coefficient maps are genuine bounded complex-linear maps. The distribution
identity is proved by Bochner integration against Schwartz tests, and Fourier
commutation follows through the injective L² distribution embedding.
-/
noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace FourierCoefficientMap

section NormSquared
variable {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] (μ : Measure B)

theorem lp_norm_sq_eq_integral (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

end NormSquared

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Actual distributional coefficient map equality, including integrability of the test pairing. -/
theorem coefficient_distribution_apply (L : F →L[ℂ] G) (u : Lp F 2 (volume : Measure E))
    (φ : 𝓢(E, ℂ)) :
    (L.compLp u : 𝓢'(E, G)) φ = L ((u : 𝓢'(E, F)) φ) := by
  have hi : Integrable (fun x : E => φ x • u x) volume :=
    memLp_one_iff_integrable.mp ((φ.memLp 2 volume).smul (Lp.memLp u))
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp u] with x hx
  rw [hx, map_smul]

/-- Fourier commutes with the genuine lifted coefficient map on L². -/
theorem fourier_compLp (L : F →L[ℂ] G) (u : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLp u) = L.compLp (𝓕 u) := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := G) (μ := (volume : Measure E)) (p := 2))
  change ((𝓕 (L.compLp u) : Lp G 2 (volume : Measure E)) : 𝓢'(E, G)) = (L.compLp (𝓕 u) : 𝓢'(E, G))
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext φ
  change (L.compLp u : 𝓢'(E, G)) (𝓕 φ) = (L.compLp (𝓕 u) : 𝓢'(E, G)) φ
  rw [coefficient_distribution_apply, coefficient_distribution_apply]
  apply congrArg L
  exact congrArg (fun T : 𝓢'(E, F) => T φ) (Lp.fourier_toTemperedDistribution_eq u)

/-- The inverse Fourier coefficient bridge follows from the actual Fourier equivalence. -/
theorem fourierInv_compLp (L : F →L[ℂ] G) (u : Lp F 2 (volume : Measure E)) :
    𝓕⁻ (L.compLp u) = L.compLp (𝓕⁻ u) := by
  apply (Lp.fourierTransformₗᵢ E G).injective
  change 𝓕 (𝓕⁻ (L.compLp u)) = 𝓕 (L.compLp (𝓕⁻ u))
  rw [fourier_fourierInv_eq, fourier_compLp, fourier_fourierInv_eq]

/-- The proved derivative blocks have their genuine normalized Fourier multiplier formula. -/
theorem fourier_derivative (m : E) (u : EuclideanDerivatives.H1 E F) :
    𝓕 (EuclideanDerivatives.derivative m u) =
      (2 * (Real.pi : ℂ) * Complex.I) •
        BoundedMultiplier.clm volume (EuclideanDerivatives.derivativeCoefficient m) (𝓕 u.toLp) := by
  rw [EuclideanDerivatives.derivative_apply, fourier_smul,
    EuclideanDerivatives.multiplier_apply, fourier_fourierInv_eq]

/-- The value realization has the inverse Bessel Fourier multiplier formula. -/
theorem fourier_value (u : EuclideanDerivatives.H1 E F) :
    𝓕 (EuclideanDerivatives.value u) =
      BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp) := by
  rw [EuclideanDerivatives.value_apply, EuclideanDerivatives.multiplier_apply, fourier_fourierInv_eq]

end FourierCoefficientMap
end KnotHolonomy.Dots.Development.SingularAnalysis
