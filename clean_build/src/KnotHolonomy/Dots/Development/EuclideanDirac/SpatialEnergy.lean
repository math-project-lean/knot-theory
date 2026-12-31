import KnotHolonomy.Dots.Development.EuclideanDirac.SpatialDistributionOperator
import KnotHolonomy.Dots.Development.SingularAnalysis.CoulombASDEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory FourierTransform
open scoped SchwartzMap Matrix
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian
abbrev SpatialL2 := Lp ComplexForm 2 (volume : Measure Spatial)
abbrev SpatialH1 := EuclideanDerivatives.H1 Spatial ComplexForm
private def direction (j : Fin 3) : Spatial := EuclideanSpace.basisFun (Fin 3) ℝ j
private def fourierSymbol (xi : Spatial) (u : ComplexForm) : ComplexForm :=
 (2 * (Real.pi : ℂ) * Complex.I) • complexClifford xi u
private theorem norm_fourierSymbol_apply_sq (xi : Spatial) (u : ComplexForm) :
 ‖fourierSymbol xi u‖^2 = (2 * Real.pi)^2 * ‖xi‖^2 * ‖u‖^2 := by
 simp only [fourierSymbol, norm_smul, mul_pow, norm_mul, Complex.norm_I, mul_one,
   norm_complexClifford_sq]
 simp [Complex.norm_real, Real.norm_eq_abs, mul_assoc]
private theorem normalized_symbol_decompose (xi : Spatial) (a : ComplexForm) :
 (∑ j : Fin 3, spatialCoefficient j (EuclideanDerivatives.derivativeSymbol (direction j) xi • a)) =
 EuclideanDerivatives.valueSymbol xi • complexClifford xi a := by
 rw [complexClifford_decompose, Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [map_smul, smul_smul]
 have hcoord : inner ℝ xi (EuclideanSpace.basisFun (Fin 3) ℝ j) = xi j := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_single_left]
 simp only [EuclideanDerivatives.derivativeSymbol, EuclideanDerivatives.valueSymbol,
  Complex.ofReal_mul, spatialCoefficient, direction, hcoord]
 rw [mul_comm]
private theorem fourier_spatialH1Operator (u : SpatialH1) :
 𝓕 (spatialH1Operator u) = ∑ j : Fin 3, (spatialCoefficient j).compLp
  ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
  (EuclideanDerivatives.derivativeCoefficient (direction j)) (𝓕 u.toLp)) := by
 rw [spatialH1Operator_apply, fourier_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [FourierCoefficientMap.fourier_compLp]
 exact congrArg (spatialCoefficient j).compLp (FourierCoefficientMap.fourier_derivative (direction j) u)
private theorem coefficient_fourier_ae (j : Fin 3) (g : SpatialL2) :
    (spatialCoefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) •
        BoundedMultiplier.clm volume (EuclideanDerivatives.derivativeCoefficient (direction j)) g) =ᵐ[volume]
      (fun ξ => (2 * (Real.pi : ℂ) * Complex.I) •
        spatialCoefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • g ξ)) := by
  let M : SpatialL2 := BoundedMultiplier.clm volume
    (EuclideanDerivatives.derivativeCoefficient (direction j)) g
  have hm : M =ᵐ[volume] (fun ξ => EuclideanDerivatives.derivativeSymbol (direction j) ξ • g ξ) :=
    BoundedMultiplier.linearMap_ae volume (EuclideanDerivatives.derivativeCoefficient (direction j)) g
  filter_upwards [(spatialCoefficient j).coeFn_compLp ((2 * (Real.pi : ℂ) * Complex.I) • M),
    Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I) M, hm] with ξ hc hs hmξ
  change ((spatialCoefficient j).compLp ((2 * (Real.pi : ℂ) * Complex.I) • M)) ξ = _
  rw [hc, hs]
  change spatialCoefficient j ((2 * (Real.pi : ℂ) * Complex.I) • M ξ) = _
  rw [hmξ, map_smul]

private theorem fourier_symbol_assembly (ξ : Spatial) (a : ComplexForm) :
    (∑ j : Fin 3, (2 * (Real.pi : ℂ) * Complex.I) •
      spatialCoefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • a)) =
        fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • a) := by
  rw [← Finset.smul_sum, normalized_symbol_decompose]
  change (2 * (Real.pi : ℂ) * Complex.I) • (EuclideanDerivatives.valueSymbol ξ • complexClifford ξ a) =
    (2 * (Real.pi : ℂ) * Complex.I) • complexClifford ξ (EuclideanDerivatives.valueSymbol ξ • a)
  rw [map_smul]

private theorem sum_multipliers_ae (g : SpatialL2) :
    (∑ j : Fin 3, (spatialCoefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
        (EuclideanDerivatives.derivativeCoefficient (direction j)) g)) =ᵐ[volume]
      (fun ξ => fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • g ξ)) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j : Fin 3 => (spatialCoefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
        (EuclideanDerivatives.derivativeCoefficient (direction j)) g)),
    (ae_all_iff.mpr (fun j => coefficient_fourier_ae j g))] with ξ hs hj
  rw [hs]
  change (∑ j : Fin 3, ((spatialCoefficient j).compLp
    ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
      (EuclideanDerivatives.derivativeCoefficient (direction j)) g)) ξ) = _
  calc
    _ = ∑ j : Fin 3, (2 * (Real.pi : ℂ) * Complex.I) •
        spatialCoefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • g ξ) :=
      Finset.sum_congr rfl (fun j _ => hj j)
    _ = _ := fourier_symbol_assembly ξ (g ξ)

/-- A.e. Fourier formula for the actual four-dimensional block on every H¹ input. -/
theorem fourier_spatialH1Operator_ae (u : SpatialH1) :
    (𝓕 (spatialH1Operator u) : SpatialL2) =ᵐ[volume]
      (fun ξ => fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • (𝓕 u.toLp) ξ)) := by
  rw [fourier_spatialH1Operator]
  exact sum_multipliers_ae (𝓕 u.toLp)

private theorem fourier_value_ae (u : SpatialH1) :
    (𝓕 (EuclideanDerivatives.value u) : SpatialL2) =ᵐ[volume]
      (fun ξ => EuclideanDerivatives.valueSymbol ξ • (𝓕 u.toLp) ξ) := by
  rw [FourierCoefficientMap.fourier_value]
  exact BoundedMultiplier.linearMap_ae volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)

/-- The actual principal symbol acts on the actual value Fourier transform, a.e. on the full domain. -/
theorem fourier_principal_symbol (u : SpatialH1) :
    ∀ᵐ ξ ∂(volume : Measure Spatial), (𝓕 (spatialH1Operator u) : SpatialL2) ξ =
      fourierSymbol ξ ((𝓕 (EuclideanDerivatives.value u) : SpatialL2) ξ) := by
  filter_upwards [fourier_spatialH1Operator_ae u, fourier_value_ae u] with ξ hd hv
  rw [hd, hv]

private theorem norm_valueSymbol_sq (ξ : Spatial) :
    ‖EuclideanDerivatives.valueSymbol ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
  rw [EuclideanDerivatives.valueSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_neg_one]

/-- Pointwise exact energy identity; it includes zero frequency and the necessary value term. -/
theorem frequency_energy_identity (ξ : Spatial) (a : ComplexForm) :
    ‖a‖ ^ 2 = ‖EuclideanDerivatives.valueSymbol ξ • a‖ ^ 2 +
      ((2 * Real.pi)⁻¹) ^ 2 * ‖fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • a)‖ ^ 2 := by
  rw [norm_fourierSymbol_apply_sq, norm_smul, mul_pow, norm_valueSymbol_sq]
  have hw : 1 + ‖ξ‖ ^ 2 ≠ 0 := by positivity
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hw, hπ]

/-- Exact global Euclidean elliptic identity on the actual Bessel H¹ domain. -/
theorem flat_energy_identity (u : SpatialH1) :
    ‖u‖ ^ 2 = ‖EuclideanDerivatives.value u‖ ^ 2 +
      ((2 * Real.pi)⁻¹) ^ 2 * ‖spatialH1Operator u‖ ^ 2 := by
  let g : SpatialL2 := 𝓕 u.toLp
  let v : SpatialL2 := 𝓕 (EuclideanDerivatives.value u)
  let d : SpatialL2 := 𝓕 (spatialH1Operator u)
  have hpoint : ∀ᵐ ξ ∂(volume : Measure Spatial), ‖g ξ‖ ^ 2 =
      ‖v ξ‖ ^ 2 + ((2 * Real.pi)⁻¹) ^ 2 * ‖d ξ‖ ^ 2 := by
    filter_upwards [fourier_spatialH1Operator_ae u, fourier_value_ae u] with ξ hd hv
    change ‖(𝓕 u.toLp) ξ‖ ^ 2 = _
    change d ξ = _ at hd
    change v ξ = _ at hv
    rw [hd, hv]
    exact frequency_energy_identity ξ (g ξ)
  have hvInt : Integrable (fun ξ : Spatial => ‖v ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hdInt : Integrable (fun ξ : Spatial => ‖d ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable d)).mp (Lp.memLp d)
  calc
    ‖u‖ ^ 2 = ‖g‖ ^ 2 := by simp only [g, Lp.norm_fourier_eq, BesselPotentialSpace.norm_toLp_eq]
    _ = ∫ ξ, ‖g ξ‖ ^ 2 := FourierCoefficientMap.lp_norm_sq_eq_integral volume g
    _ = ∫ ξ, ‖v ξ‖ ^ 2 + ((2 * Real.pi)⁻¹) ^ 2 * ‖d ξ‖ ^ 2 := integral_congr_ae hpoint
    _ = (∫ ξ, ‖v ξ‖ ^ 2) + ((2 * Real.pi)⁻¹) ^ 2 * ∫ ξ, ‖d ξ‖ ^ 2 := by
      rw [integral_add hvInt (hdInt.const_mul _), integral_const_mul]
    _ = _ := by
      rw [← FourierCoefficientMap.lp_norm_sq_eq_integral volume v,
        ← FourierCoefficientMap.lp_norm_sq_eq_integral volume d]
      simp only [v, d, Lp.norm_fourier_eq]

/-- The actual global estimate retains L²; it is not a global invertibility estimate. -/
theorem flat_graph_estimate (u : SpatialH1) :
    ‖u‖ ≤ ‖EuclideanDerivatives.value u‖ + (2 * Real.pi)⁻¹ * ‖spatialH1Operator u‖ := by
  have h := flat_energy_identity u
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hc : 0 ≤ ‖EuclideanDerivatives.value u‖ * ((2 * Real.pi)⁻¹ * ‖spatialH1Operator u‖) := by positivity
  apply le_of_sq_le_sq (by nlinarith [hc])
  positivity

/-- Actual operator norm bound in the precise Bessel Fourier normalization. -/
theorem norm_flatOperator_le : ‖spatialH1Operator‖ ≤ 2 * Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := flat_energy_identity u
  have hπ : 0 < 2 * Real.pi := by positivity
  have he : ((2 * Real.pi)⁻¹) ^ 2 * (2 * Real.pi) ^ 2 = 1 := by field_simp
  apply le_of_sq_le_sq _ (by positivity)
  have hmul := mul_le_mul_of_nonneg_left (show ((2 * Real.pi)⁻¹) ^ 2 * ‖spatialH1Operator u‖ ^ 2 ≤ ‖u‖ ^ 2 by nlinarith)
    (sq_nonneg (2 * Real.pi))
  nlinarith


/-- Genuine L2 distributional solutions satisfy the exact Bessel graph identity. -/
theorem spatial_distribution_L2_energy (u g : SpatialL2)
 (hD : spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm)) = (g : 𝓢'(Spatial, ComplexForm))) :
 ∃ v : SpatialH1, EuclideanDerivatives.value v = u ∧ spatialH1Operator v = g ∧
  ‖v‖^2 = ‖u‖^2 + ((2 * Real.pi)⁻¹)^2 * ‖g‖^2 ∧
  ‖v‖ ≤ ‖u‖ + (2 * Real.pi)⁻¹ * ‖g‖ := by
 obtain ⟨v, hv, hg⟩ := spatial_distribution_L2_graph_regular u g hD
 refine ⟨v, hv, hg, ?_, ?_⟩
 · simpa only [hv, hg] using flat_energy_identity v
 · simpa only [hv, hg] using flat_graph_estimate v
end KnotHolonomy.Dots.Development.EuclideanDirac
