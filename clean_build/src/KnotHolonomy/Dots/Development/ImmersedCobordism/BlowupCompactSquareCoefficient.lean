import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupVerticalAngular

/-! # Actual full north/south coefficients of the compact two-form square -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem localBlowupCompactTwoForm_north_normal_form (b : ℝ) (v : ℂ × ℂ) :
    localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom v =
      realCovectorWedge (fderiv ℝ (blowupChartCutoff b) v) (localBlowupAngularChart northBlowupFrom v) +
        (blowupChartCutoff b v * blowupNormalizedPlanarDensity v.1) • complexPairHorizontalArea := by
  rw [localBlowupCompactTwoForm_north_chart, localBlowupCutoff_north_expression,
    localBlowupBaseAreaChart_north, exceptionalSphereAreaChart_north]
  have hc : localBlowupCutoff b (northBlowupFrom v) = blowupChartCutoff b v :=
    congrFun (localBlowupCutoff_north_expression b) v
  rw [hc]
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, complexPairHorizontalArea]
  unfold blowupNormalizedPlanarDensity
  ring

theorem localBlowupCompactTwoForm_south_normal_form (b : ℝ) (v : ℂ × ℂ) :
    localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom v =
      realCovectorWedge (fderiv ℝ (blowupChartCutoff b) v) (localBlowupAngularChart southBlowupFrom v) +
        (blowupChartCutoff b v * blowupNormalizedPlanarDensity v.1) • complexPairHorizontalArea := by
  rw [localBlowupCompactTwoForm_south_chart, localBlowupCutoff_south_expression,
    localBlowupBaseAreaChart_south, exceptionalSphereAreaChart_south]
  have hc : localBlowupCutoff b (southBlowupFrom v) = blowupChartCutoff b v :=
    congrFun (localBlowupCutoff_south_expression b) v
  rw [hc]
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, complexPairHorizontalArea]
  unfold blowupNormalizedPlanarDensity
  ring

def blowupCompactSquareCoefficient (b : ℝ) (v : ℂ × ℂ) : ℝ :=
  2 * blowupRadialCutoff b (blowupChartRadiusSq v) * deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) /
    (Real.pi ^ 2 * (1 + Complex.normSq v.1))

theorem blowupCompactSquareCoefficient_formula (b : ℝ) (v : ℂ × ℂ) :
    2 * (blowupChartCutoff b v * blowupNormalizedPlanarDensity v.1) *
      ((1 + Complex.normSq v.1) * deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) / Real.pi) =
      blowupCompactSquareCoefficient b v := by
  unfold blowupChartCutoff blowupNormalizedPlanarDensity blowupCompactSquareCoefficient
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos v.1).ne']

theorem blowupCompactSquareCoefficient_zero_fiber (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) (hu : v.2 = 0) :
    blowupCompactSquareCoefficient b v = 0 := by
  have hr : blowupChartRadiusSq v = 0 := by simp [blowupChartRadiusSq,hu]
  unfold blowupCompactSquareCoefficient
  rw [hr, blowupRadialCutoff_deriv_near_zero b 0 hb (half_pos hb)]
  ring

/-- Full actual north coefficient, including the zero fiber without invoking any offzero angular formula there. -/
theorem localBlowupCompactSquare_north_coefficient (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    localBlowupFourFormChartCoefficient (localBlowupCompactSquare b) northBlowupFrom v =
      blowupCompactSquareCoefficient b v := by
  rw [localBlowupFourFormChartCoefficient, localBlowupCompactSquare_chart,
    localBlowupCompactTwoForm_north_normal_form, realTwoFormWedge_horizontal_square]
  by_cases hu : v.2 = 0
  · rw [blowup_radial_angular_vertical_det_zero b v hu, mul_zero, blowupCompactSquareCoefficient_zero_fiber b hb v hu]
  · have hη := localBlowupAngularChart_vertical_north v hu
    rw [blowup_radial_angular_vertical_det b v hu _ hη.1 hη.2]
    exact blowupCompactSquareCoefficient_formula b v

/-- The same literal coefficient holds in the full actual south chart. -/
theorem localBlowupCompactSquare_south_coefficient (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    localBlowupFourFormChartCoefficient (localBlowupCompactSquare b) southBlowupFrom v =
      blowupCompactSquareCoefficient b v := by
  rw [localBlowupFourFormChartCoefficient, localBlowupCompactSquare_chart,
    localBlowupCompactTwoForm_south_normal_form, realTwoFormWedge_horizontal_square]
  by_cases hu : v.2 = 0
  · rw [blowup_radial_angular_vertical_det_zero b v hu, mul_zero, blowupCompactSquareCoefficient_zero_fiber b hb v hu]
  · have hη := localBlowupAngularChart_vertical_south v hu
    rw [blowup_radial_angular_vertical_det b v hu _ hη.1 hη.2]
    exact blowupCompactSquareCoefficient_formula b v

end KnotHolonomy.Dots.Development.ImmersedCobordism
