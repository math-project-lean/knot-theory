import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombOperator

/-!
# Exact full-colour four-dimensional elliptic energy identity

The low-frequency value term is retained. The proof uses the actual Fourier
symbol of the actual derivative block and the actual Bessel H¹ normalization.
No inverse or Fredholm theorem on all of ℝ⁴ is inferred.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory FourierTransform
open scoped SchwartzMap Matrix

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace SU2OneForm

private theorem coefficient_fourier_ae (j : Fin 4) (g : TargetL2) :
    (coefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) •
        BoundedMultiplier.clm volume (EuclideanDerivatives.derivativeCoefficient (direction j)) g) =ᵐ[volume]
      (fun ξ => (2 * (Real.pi : ℂ) * Complex.I) •
        coefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • g ξ)) := by
  let M : TargetL2 := BoundedMultiplier.clm volume
    (EuclideanDerivatives.derivativeCoefficient (direction j)) g
  have hm : M =ᵐ[volume] (fun ξ => EuclideanDerivatives.derivativeSymbol (direction j) ξ • g ξ) :=
    BoundedMultiplier.linearMap_ae volume (EuclideanDerivatives.derivativeCoefficient (direction j)) g
  filter_upwards [(coefficient j).coeFn_compLp ((2 * (Real.pi : ℂ) * Complex.I) • M),
    Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I) M, hm] with ξ hc hs hmξ
  change ((coefficient j).compLp ((2 * (Real.pi : ℂ) * Complex.I) • M)) ξ = _
  rw [hc, hs]
  change coefficient j ((2 * (Real.pi : ℂ) * Complex.I) • M ξ) = _
  rw [hmξ, map_smul]

private theorem fourier_symbol_assembly (ξ : Base) (a : ComplexForm) :
    (∑ j : Fin 4, (2 * (Real.pi : ℂ) * Complex.I) •
      coefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • a)) =
        fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • a) := by
  rw [← Finset.smul_sum, normalized_symbol_decompose]
  change (2 * (Real.pi : ℂ) * Complex.I) • (EuclideanDerivatives.valueSymbol ξ • symbolCLM ξ a) =
    (2 * (Real.pi : ℂ) * Complex.I) • symbolCLM ξ (EuclideanDerivatives.valueSymbol ξ • a)
  rw [map_smul]

private theorem sum_multipliers_ae (g : TargetL2) :
    (∑ j : Fin 4, (coefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
        (EuclideanDerivatives.derivativeCoefficient (direction j)) g)) =ᵐ[volume]
      (fun ξ => fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • g ξ)) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j : Fin 4 => (coefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
        (EuclideanDerivatives.derivativeCoefficient (direction j)) g)),
    (ae_all_iff.mpr (fun j => coefficient_fourier_ae j g))] with ξ hs hj
  rw [hs]
  change (∑ j : Fin 4, ((coefficient j).compLp
    ((2 * (Real.pi : ℂ) * Complex.I) • BoundedMultiplier.clm volume
      (EuclideanDerivatives.derivativeCoefficient (direction j)) g)) ξ) = _
  calc
    _ = ∑ j : Fin 4, (2 * (Real.pi : ℂ) * Complex.I) •
        coefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • g ξ) :=
      Finset.sum_congr rfl (fun j _ => hj j)
    _ = _ := fourier_symbol_assembly ξ (g ξ)

/-- A.e. Fourier formula for the actual four-dimensional block on every H¹ input. -/
theorem fourier_flatOperator_ae (u : OneFormH1) :
    (𝓕 (flatOperator u) : TargetL2) =ᵐ[volume]
      (fun ξ => fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • (𝓕 u.toLp) ξ)) := by
  rw [fourier_flatOperator]
  exact sum_multipliers_ae (𝓕 u.toLp)

private theorem fourier_value_ae (u : OneFormH1) :
    (𝓕 (EuclideanDerivatives.value u) : TargetL2) =ᵐ[volume]
      (fun ξ => EuclideanDerivatives.valueSymbol ξ • (𝓕 u.toLp) ξ) := by
  rw [FourierCoefficientMap.fourier_value]
  exact BoundedMultiplier.linearMap_ae volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)

/-- The actual principal symbol acts on the actual value Fourier transform, a.e. on the full domain. -/
theorem fourier_principal_symbol (u : OneFormH1) :
    ∀ᵐ ξ ∂(volume : Measure Base), (𝓕 (flatOperator u) : TargetL2) ξ =
      fourierSymbol ξ ((𝓕 (EuclideanDerivatives.value u) : TargetL2) ξ) := by
  filter_upwards [fourier_flatOperator_ae u, fourier_value_ae u] with ξ hd hv
  rw [hd, hv]

private theorem norm_valueSymbol_sq (ξ : Base) :
    ‖EuclideanDerivatives.valueSymbol ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
  rw [EuclideanDerivatives.valueSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_neg_one]

/-- Pointwise exact energy identity; it includes zero frequency and the necessary value term. -/
theorem frequency_energy_identity (ξ : Base) (a : ComplexForm) :
    ‖a‖ ^ 2 = ‖EuclideanDerivatives.valueSymbol ξ • a‖ ^ 2 +
      ((2 * Real.pi)⁻¹) ^ 2 * ‖fourierSymbol ξ (EuclideanDerivatives.valueSymbol ξ • a)‖ ^ 2 := by
  rw [norm_fourierSymbol_apply_sq, norm_smul, mul_pow, norm_valueSymbol_sq]
  have hw : 1 + ‖ξ‖ ^ 2 ≠ 0 := by positivity
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hw, hπ]

/-- Exact global Euclidean elliptic identity on the actual Bessel H¹ domain. -/
theorem flat_energy_identity (u : OneFormH1) :
    ‖u‖ ^ 2 = ‖EuclideanDerivatives.value u‖ ^ 2 +
      ((2 * Real.pi)⁻¹) ^ 2 * ‖flatOperator u‖ ^ 2 := by
  let g : TargetL2 := 𝓕 u.toLp
  let v : TargetL2 := 𝓕 (EuclideanDerivatives.value u)
  let d : TargetL2 := 𝓕 (flatOperator u)
  have hpoint : ∀ᵐ ξ ∂(volume : Measure Base), ‖g ξ‖ ^ 2 =
      ‖v ξ‖ ^ 2 + ((2 * Real.pi)⁻¹) ^ 2 * ‖d ξ‖ ^ 2 := by
    filter_upwards [fourier_flatOperator_ae u, fourier_value_ae u] with ξ hd hv
    change ‖(𝓕 u.toLp) ξ‖ ^ 2 = _
    change d ξ = _ at hd
    change v ξ = _ at hv
    rw [hd, hv]
    exact frequency_energy_identity ξ (g ξ)
  have hvInt : Integrable (fun ξ : Base => ‖v ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hdInt : Integrable (fun ξ : Base => ‖d ξ‖ ^ 2) volume :=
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
theorem flat_graph_estimate (u : OneFormH1) :
    ‖u‖ ≤ ‖EuclideanDerivatives.value u‖ + (2 * Real.pi)⁻¹ * ‖flatOperator u‖ := by
  have h := flat_energy_identity u
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hc : 0 ≤ ‖EuclideanDerivatives.value u‖ * ((2 * Real.pi)⁻¹ * ‖flatOperator u‖) := by positivity
  apply le_of_sq_le_sq (by nlinarith [hc])
  positivity

/-- Actual operator norm bound in the precise Bessel Fourier normalization. -/
theorem norm_flatOperator_le : ‖flatOperator‖ ≤ 2 * Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := flat_energy_identity u
  have hπ : 0 < 2 * Real.pi := by positivity
  have he : ((2 * Real.pi)⁻¹) ^ 2 * (2 * Real.pi) ^ 2 = 1 := by field_simp
  apply le_of_sq_le_sq _ (by positivity)
  have hmul := mul_le_mul_of_nonneg_left (show ((2 * Real.pi)⁻¹) ^ 2 * ‖flatOperator u‖ ^ 2 ≤ ‖u‖ ^ 2 by nlinarith)
    (sq_nonneg (2 * Real.pi))
  nlinarith

/-- The actual unbounded flat differential graph in value/output L² spaces. -/
def flatGraphMap : OneFormH1 →L[ℂ] (TargetL2 × TargetL2) :=
  EuclideanDerivatives.value.prod flatOperator

theorem flatGraph_isClosed : IsClosed (Set.range flatGraphMap) := by
  have hc : 0 ≤ 1 + (2 * Real.pi)⁻¹ := by positivity
  have ha : AntilipschitzWith ⟨1 + (2 * Real.pi)⁻¹, hc⟩ flatGraphMap := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    have hv : ‖EuclideanDerivatives.value u‖ ≤ ‖flatGraphMap u‖ := le_max_left _ _
    have hd : ‖flatOperator u‖ ≤ ‖flatGraphMap u‖ := le_max_right _ _
    have h := flat_graph_estimate u
    change ‖u‖ ≤ (1 + (2 * Real.pi)⁻¹) * ‖flatGraphMap u‖
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)]
  exact ha.isClosed_range flatGraphMap.uniformContinuous

theorem flat_value_injective : Function.Injective (EuclideanDerivatives.value (E := Base) (F := ComplexForm)) :=
  EuclideanDerivatives.value_injective

/-- The actual differential domain is dense in value L². -/
theorem flat_value_denseRange : DenseRange (EuclideanDerivatives.value (E := Base) (F := ComplexForm)) := by
  apply Dense.mono ?_ (SchwartzMap.denseRange_toLpCLM (E := Base) (F := ComplexForm)
    (μ := (volume : Measure Base)) (p := 2) ENNReal.ofNat_ne_top)
  rintro _ ⟨a, rfl⟩
  exact ⟨EuclideanSchwartzCore.lift a, EuclideanSchwartzCore.value_lift a⟩

/-- The closed graph is exactly the closure of the actual differential graph on the Schwartz core. -/
theorem flatGraph_closure_schwartz :
    closure (Set.range (fun a : 𝓢(Base, ComplexForm) => flatGraphMap (EuclideanSchwartzCore.lift a))) =
      Set.range flatGraphMap := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨a, rfl⟩
      exact ⟨EuclideanSchwartzCore.lift a, rfl⟩
    · exact flatGraph_isClosed
  · rintro _ ⟨u, rfl⟩
    have h := mem_closure_image flatGraphMap.continuous.continuousAt
      (EuclideanSchwartzCore.lift_denseRange (E := Base) (F := ComplexForm) u)
    simpa only [← Set.range_comp, Function.comp_def] using h

end SU2OneForm
end KnotHolonomy.Dots.Development.SingularAnalysis
