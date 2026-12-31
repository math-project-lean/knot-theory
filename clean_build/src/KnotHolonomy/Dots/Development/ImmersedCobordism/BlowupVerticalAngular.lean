import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupRadialChartDerivative

/-! # Actual vertical angular determinant with the physical complex orientation -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem complex_vertical_angular_identity (u : ℂ) (hu : u ≠ 0) :
    u.re * (Complex.I / u).im - u.im * (1 / u).im = 1 := by
  have h := congrArg Complex.re (mul_inv_cancel₀ hu)
  simpa [div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using h

theorem localBlowupAngularChart_vertical_north (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart northBlowupFrom v (0,1) = (1 / v.2).im / (2 * Real.pi) ∧
      localBlowupAngularChart northBlowupFrom v (0,Complex.I) = (Complex.I / v.2).im / (2 * Real.pi) := by
  constructor <;> rw [localBlowupAngularChart_north_formula v _ hu] <;> simp

theorem localBlowupAngularChart_vertical_south (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart southBlowupFrom v (0,1) = (1 / v.2).im / (2 * Real.pi) ∧
      localBlowupAngularChart southBlowupFrom v (0,Complex.I) = (Complex.I / v.2).im / (2 * Real.pi) := by
  constructor <;> rw [localBlowupAngularChart_south_formula v _ hu] <;> simp

theorem blowup_radial_angular_vertical_det (b : ℝ) (v : ℂ × ℂ) (hu : v.2 ≠ 0)
    (η : (ℂ × ℂ) →L[ℝ] ℝ)
    (hη0 : η (0,1) = (1 / v.2).im / (2 * Real.pi))
    (hη1 : η (0,Complex.I) = (Complex.I / v.2).im / (2 * Real.pi)) :
    (fderiv ℝ (blowupChartCutoff b) v (0,1)) * η (0,Complex.I) -
      η (0,1) * (fderiv ℝ (blowupChartCutoff b) v (0,Complex.I)) =
      (1 + Complex.normSq v.1) * deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) / Real.pi := by
  rw [blowupChartCutoff_vertical_one, blowupChartCutoff_vertical_I, hη0, hη1]
  calc
    _ = ((1 + Complex.normSq v.1) * deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) / Real.pi) *
        (v.2.re * (Complex.I / v.2).im - v.2.im * (1 / v.2).im) := by ring
    _ = _ := by rw [complex_vertical_angular_identity v.2 hu, mul_one]

theorem blowup_radial_angular_vertical_det_zero (b : ℝ) (v : ℂ × ℂ) (hu : v.2 = 0)
    (η : (ℂ × ℂ) →L[ℝ] ℝ) :
    (fderiv ℝ (blowupChartCutoff b) v (0,1)) * η (0,Complex.I) -
      η (0,1) * (fderiv ℝ (blowupChartCutoff b) v (0,Complex.I)) = 0 := by
  rw [blowupChartCutoff_vertical_one, blowupChartCutoff_vertical_I, hu]
  simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
