import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSquarePlanarIntegral

/-! # Actual product integrability and normalized square coefficient integral -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupSquareFiberScale (z : ℂ) : ℝ := 2 / (Real.pi ^ 2 * (1 + Complex.normSq z))

theorem blowupSquareFiberScale_pos (z : ℂ) : 0 < blowupSquareFiberScale z := by
  unfold blowupSquareFiberScale
  exact div_pos (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos) (sphere_chart_denominator_pos z))

theorem blowupCompactSquareCoefficient_fiber (b : ℝ) (z u : ℂ) :
    blowupCompactSquareCoefficient b (z,u) = blowupSquareFiberScale z * blowupSquarePlanarProduct b (1 + Complex.normSq z) u := by
  unfold blowupCompactSquareCoefficient blowupChartRadiusSq blowupSquareFiberScale blowupSquarePlanarProduct
  ring

theorem blowupCompactSquareCoefficient_fiber_integrable (b : ℝ) (hb : 0 < b) (z : ℂ) :
    Integrable (fun u : ℂ => blowupCompactSquareCoefficient b (z,u)) := by
  simp_rw [blowupCompactSquareCoefficient_fiber]
  exact (blowupSquarePlanarProduct_integrable b _ hb (sphere_chart_denominator_pos z)).const_mul _

theorem blowupCompactSquareCoefficient_fiber_integral (b : ℝ) (hb : 0 < b) (z : ℂ) :
    (∫ u : ℂ, blowupCompactSquareCoefficient b (z,u)) = -blowupNormalizedPlanarDensity z := by
  simp_rw [blowupCompactSquareCoefficient_fiber]
  rw [integral_const_mul, blowupSquarePlanarProduct_integral b _ hb (sphere_chart_denominator_pos z)]
  unfold blowupSquareFiberScale blowupNormalizedPlanarDensity
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']

theorem blowupCompactSquareCoefficient_fiber_norm_integral (b : ℝ) (hb : 0 < b) (z : ℂ) :
    (∫ u : ℂ, ‖blowupCompactSquareCoefficient b (z,u)‖) = blowupNormalizedPlanarDensity z := by
  have he : (fun u : ℂ => ‖blowupCompactSquareCoefficient b (z,u)‖) =
      fun u => blowupSquareFiberScale z * ‖blowupSquarePlanarProduct b (1 + Complex.normSq z) u‖ := by
    funext u
    rw [blowupCompactSquareCoefficient_fiber, norm_mul, Real.norm_eq_abs, abs_of_pos (blowupSquareFiberScale_pos z)]
  rw [he, integral_const_mul, blowupSquarePlanarProduct_norm_integral b _ hb (sphere_chart_denominator_pos z)]
  unfold blowupSquareFiberScale blowupNormalizedPlanarDensity
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']

theorem blowupCompactSquareCoefficient_continuous (b : ℝ) : Continuous (blowupCompactSquareCoefficient b) := by
  have hr : Continuous blowupChartRadiusSq :=
    (continuous_const.add (Complex.continuous_normSq.comp continuous_fst)).mul
      (Complex.continuous_normSq.comp continuous_snd)
  have hρ := (blowupRadialCutoff_smooth b).continuous.comp hr
  have hρ' := ((blowupRadialCutoff_smooth b).continuous_deriv (by simp)).comp hr
  exact ((continuous_const.mul hρ).mul hρ').div
    (continuous_const.mul (continuous_const.add (Complex.continuous_normSq.comp continuous_fst)))
    (fun v => mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (sphere_chart_denominator_pos v.1).ne')

/-- This is true product integrability, proved using the actual norm integrals of the fibers. -/
theorem blowupCompactSquareCoefficient_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (blowupCompactSquareCoefficient b) := by
  change Integrable (blowupCompactSquareCoefficient b) ((volume : Measure ℂ).prod (volume : Measure ℂ))
  apply (integrable_prod_iff (blowupCompactSquareCoefficient_continuous b).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (blowupCompactSquareCoefficient_fiber_integrable b hb)
  · have he : (fun z : ℂ => ∫ u : ℂ, ‖blowupCompactSquareCoefficient b (z,u)‖) = blowupNormalizedPlanarDensity :=
      funext (blowupCompactSquareCoefficient_fiber_norm_integral b hb)
    rw [he]
    exact blowupNormalizedPlanarDensity_integrable

theorem blowupCompactSquareCoefficient_integral (b : ℝ) (hb : 0 < b) :
    (∫ v : ℂ × ℂ, blowupCompactSquareCoefficient b v) = -1 := by
  change (∫ v : ℂ × ℂ, blowupCompactSquareCoefficient b v ∂((volume : Measure ℂ).prod (volume : Measure ℂ))) = -1
  rw [integral_prod _ (blowupCompactSquareCoefficient_integrable b hb)]
  simp_rw [blowupCompactSquareCoefficient_fiber_integral b hb]
  rw [integral_neg, blowupNormalizedPlanarDensity_integral]

end KnotHolonomy.Dots.Development.ImmersedCobordism
