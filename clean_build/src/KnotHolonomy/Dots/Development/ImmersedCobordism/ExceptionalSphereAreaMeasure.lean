import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAreaForm
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupScalarNormalization
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Measure determined by the actual sphere area form in both charts

The full chart coefficient and the actual omitted pole are retained explicitly.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem exceptionalAreaDensity_pos (z : ℂ) : 0 < blowupNormalizedPlanarDensity z :=
  one_div_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos (sphere_chart_denominator_pos z)))

theorem exceptionalAreaDensity_smooth : ContDiff ℝ ∞ blowupNormalizedPlanarDensity :=
  contDiff_const.div (contDiff_const.mul ((contDiff_const.add complex_normSq_smooth).pow 2))
    (fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (sphere_chart_denominator_pos z).ne'))

theorem northSphere_range : range northSphere = northSphereChart.source := by
  ext s
  constructor
  · rintro ⟨z,rfl⟩
    exact northSphere_height_ne_neg_one z
  · intro hs
    exact ⟨northSlope s, northSphere_northSlope s hs⟩

theorem northSphere_omitted_pole : (range northSphere)ᶜ = {southSphere 0} := by
  ext s
  rw [northSphere_range]
  constructor
  · intro hs
    have hh : blowupHeight s = -1 := not_not.mp hs
    have ht : blowupHeight s ≠ 1 := by rw [hh]; norm_num
    have he := southSphere_southSlope s ht
    have hz : southSlope s = 0 := by
      apply (southSphere_height_eq_neg_one_iff _).mp
      rw [he, hh]
    rw [hz] at he
    exact he.symm
  · intro hs
    rw [mem_singleton_iff] at hs
    subst s
    change ¬blowupHeight (southSphere 0) ≠ -1
    rw [(southSphere_height_eq_neg_one_iff 0).mpr rfl]
    simp

theorem sphere_nonzero_ae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
  apply ae_iff.mpr
  change (volume : Measure ℂ) {z | ¬z ≠ 0} = 0
  simp

theorem southSphere_reciprocal (z : ℂ) (hz : z ≠ 0) :
    southSphere z⁻¹ = northSphere z := by
  have ht : blowupHeight (northSphere z) ≠ 1 :=
    fun h => hz ((northSphere_height_eq_one_iff z).mp h)
  have he := southSphere_southSlope (northSphere z) ht
  rwa [southSlope_northSphere z hz] at he

theorem exceptionalAreaDensity_transition (z : ℂ) (hz : z ≠ 0) :
    LinearMap.det (fderiv ℝ (fun w : ℂ => w⁻¹) z).toLinearMap *
      blowupNormalizedPlanarDensity z⁻¹ = blowupNormalizedPlanarDensity z := by
  have hj : LinearMap.det (fderiv ℝ (fun w : ℂ => w⁻¹) z).toLinearMap =
      Complex.normSq z⁻¹ ^ 2 := by
    rw [sphere_inverse_real_jacobian z hz]
    simp [map_pow, inv_pow]
  rw [hj]
  have hm : Complex.normSq z * Complex.normSq z⁻¹ = 1 := by
    rw [← Complex.normSq_mul, mul_inv_cancel₀ hz]
    norm_num
  have he : 1 + Complex.normSq z⁻¹ = (1 + Complex.normSq z) * Complex.normSq z⁻¹ := by
    nlinarith
  change Complex.normSq z⁻¹ ^ 2 * (1 / (Real.pi * (1 + Complex.normSq z⁻¹)^2)) =
    1 / (Real.pi * (1 + Complex.normSq z)^2)
  rw [he]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne',
    (Complex.normSq_pos.mpr (inv_ne_zero hz)).ne']
  simpa only [one_div] using div_self (Complex.normSq_pos.mpr (inv_ne_zero hz)).ne'


def exceptionalSphereCoordinateMeasure : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (blowupNormalizedPlanarDensity z))

def exceptionalSphereAreaMeasure : Measure BlowupSphere :=
  Measure.map northSphere exceptionalSphereCoordinateMeasure

theorem exceptionalSphereAreaDensity_measurable :
    Measurable (fun z : ℂ => ENNReal.ofReal (blowupNormalizedPlanarDensity z)) :=
  exceptionalAreaDensity_smooth.continuous.measurable.ennreal_ofReal

theorem exceptionalAreaDensity_ennreal_transition (z : ℂ) (hz : z ≠ 0) :
    ENNReal.ofReal |LinearMap.det (fderiv ℝ (fun w : ℂ => w⁻¹) z).toLinearMap| *
      ENNReal.ofReal (blowupNormalizedPlanarDensity z⁻¹) =
        ENNReal.ofReal (blowupNormalizedPlanarDensity z) := by
  rw [abs_of_pos (sphere_inverse_real_jacobian_pos z hz),
    ← ENNReal.ofReal_mul (sphere_inverse_real_jacobian_pos z hz).le,
    exceptionalAreaDensity_transition z hz]

/-- Actual change of variables; both omitted coordinate origins are explicitly null. -/
theorem exceptionalSphere_chart_lintegral (f : BlowupSphere → ℝ≥0∞) :
    (∫⁻ z : ℂ, ENNReal.ofReal (blowupNormalizedPlanarDensity z) * f (northSphere z)) =
      ∫⁻ z : ℂ, ENNReal.ofReal (blowupNormalizedPlanarDensity z) * f (southSphere z) := by
  let S : Set ℂ := {z | z ≠ 0}
  have hS : IsOpen S := isOpen_ne.preimage continuous_id
  have hInj : InjOn (fun z : ℂ => z⁻¹) S := inv_injective.injOn
  have hIm : (fun z : ℂ => z⁻¹) '' S = S := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact inv_ne_zero hw
    · intro hz
      exact ⟨z⁻¹, inv_ne_zero hz, inv_inv z⟩
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ)
    hS.measurableSet
    (fun z hz => ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    hInj (fun z => ENNReal.ofReal (blowupNormalizedPlanarDensity z) * f (southSphere z))
  rw [hIm] at hchange
  have he : (∫⁻ z in S, ENNReal.ofReal (blowupNormalizedPlanarDensity z) * f (northSphere z)) =
      ∫⁻ z in S, ENNReal.ofReal (blowupNormalizedPlanarDensity z) * f (southSphere z) := by
    rw [hchange]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    rw [southSphere_reciprocal z hz, ← mul_assoc, exceptionalAreaDensity_ennreal_transition z hz]
  have hres : (volume : Measure ℂ).restrict S = volume :=
    Measure.restrict_eq_self_of_ae_mem sphere_nonzero_ae
  rwa [hres] at he

theorem exceptionalSphereAreaMeasure_south :
    exceptionalSphereAreaMeasure = Measure.map southSphere exceptionalSphereCoordinateMeasure := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [exceptionalSphereAreaMeasure, lintegral_map hf northSphere_continuous.measurable,
    lintegral_map hf southSphere_continuous.measurable]
  rw [exceptionalSphereCoordinateMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (g := fun z => f (northSphere z)) exceptionalSphereAreaDensity_measurable
      (hf.comp northSphere_continuous.measurable),
    lintegral_withDensity_eq_lintegral_mul volume (g := fun z => f (southSphere z)) exceptionalSphereAreaDensity_measurable
      (hf.comp southSphere_continuous.measurable)]
  exact exceptionalSphere_chart_lintegral f

end KnotHolonomy.Dots.Development.ImmersedCobordism
