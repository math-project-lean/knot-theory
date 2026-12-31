import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactSquareCoefficient

/-! # Actual intrinsic radial ratio of the compact local four-form square -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupSquareRadialRatio (b t : ℝ) : ℝ :=
  2 * blowupRadialCutoff b t * deriv (blowupRadialCutoff b) t / Real.pi ^ 2

theorem blowupCompactSquareCoefficient_density_factor (b : ℝ) (v : ℂ × ℂ) :
    blowupCompactSquareCoefficient b v = blowupSquareRadialRatio b (blowupChartRadiusSq v) * canonicalBlowupDensity v := by
  unfold blowupCompactSquareCoefficient blowupSquareRadialRatio canonicalBlowupDensity
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos v.1).ne']

theorem localBlowupCompactSquare_north_ratio (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    localBlowupFourFormRatio (northBlowupFrom v) (localBlowupCompactSquare b (northBlowupFrom v)) =
      blowupSquareRadialRatio b (blowupPhysicalRadiusSq (northBlowupFrom v)) := by
  have h := localBlowupFourFormChartCoefficient_north (localBlowupCompactSquare b) v
  rw [localBlowupCompactSquare_north_coefficient b hb v, blowupCompactSquareCoefficient_density_factor] at h
  rw [blowupPhysicalRadiusSq_eq, northBlowupFrom_physical_radius_sq]
  exact mul_right_cancel₀ (canonicalBlowupDensity_pos v).ne' h.symm

theorem localBlowupCompactSquare_south_ratio (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    localBlowupFourFormRatio (southBlowupFrom v) (localBlowupCompactSquare b (southBlowupFrom v)) =
      blowupSquareRadialRatio b (blowupPhysicalRadiusSq (southBlowupFrom v)) := by
  have h := localBlowupFourFormChartCoefficient_south (localBlowupCompactSquare b) v
  rw [localBlowupCompactSquare_south_coefficient b hb v, blowupCompactSquareCoefficient_density_factor] at h
  rw [blowupPhysicalRadiusSq_eq, southBlowupFrom_physical_radius_sq]
  exact mul_right_cancel₀ (canonicalBlowupDensity_pos v).ne' h.symm

/-- The genuine ratio of actual four-covectors is radial in the physical squared radius. -/
theorem localBlowupCompactSquare_ratio (b : ℝ) (hb : 0 < b) (x : LocalBlowup) :
    localBlowupFourFormRatio x (localBlowupCompactSquare b x) =
      blowupSquareRadialRatio b (blowupPhysicalRadiusSq x) := by
  rcases localBlowupCharts_cover x with hn | hs
  · have h := localBlowupCompactSquare_north_ratio b hb (northBlowupTo x)
    rwa [northBlowupFrom_to x hn] at h
  · have h := localBlowupCompactSquare_south_ratio b hb (southBlowupTo x)
    rwa [southBlowupFrom_to x hs] at h

end KnotHolonomy.Dots.Development.ImmersedCobordism
