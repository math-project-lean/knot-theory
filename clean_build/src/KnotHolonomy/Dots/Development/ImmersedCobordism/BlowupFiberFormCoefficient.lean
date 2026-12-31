import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFiberPullback

/-! # Actual compact two-form fiber pullbacks with their full zero-fiber treatment -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem realTwoForm_vertical_value (a η : (ℂ × ℂ) →L[ℝ] ℝ) (c : ℝ) :
    ((realCovectorWedge a η + c • complexPairHorizontalArea).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ ℂ ℂ)) ![1,Complex.I] =
      a (0,1) * η (0,Complex.I) - η (0,1) * a (0,Complex.I) := by
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, realCovectorWedge_apply,
    complexPairHorizontalArea_apply]

theorem localBlowupCompactTwoForm_native_normal_form (b : ℝ) (chart : Bool) (v : ℂ × ℂ) :
    localBlowupTwoFormChart (localBlowupCompactTwoForm b) (compactFormLocalChart chart).symm v =
      realCovectorWedge (fderiv ℝ (blowupChartCutoff b) v) (localBlowupAngularChart (compactFormLocalChart chart).symm v) +
        (blowupChartCutoff b v * blowupNormalizedPlanarDensity v.1) • complexPairHorizontalArea := by
  cases chart
  · exact localBlowupCompactTwoForm_north_normal_form b v
  · exact localBlowupCompactTwoForm_south_normal_form b v

theorem localBlowupAngularChart_vertical_native (chart : Bool) (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart (compactFormLocalChart chart).symm v (0,1) = (1 / v.2).im / (2 * Real.pi) ∧
      localBlowupAngularChart (compactFormLocalChart chart).symm v (0,Complex.I) = (Complex.I / v.2).im / (2 * Real.pi) := by
  cases chart
  · exact localBlowupAngularChart_vertical_north v hu
  · exact localBlowupAngularChart_vertical_south v hu

def blowupFiberDensity (b : ℝ) (z u : ℂ) : ℝ :=
  (1 + Complex.normSq z) * deriv (blowupRadialCutoff b) ((1 + Complex.normSq z) * Complex.normSq u) / Real.pi

theorem blowupFiberDensity_zero (b : ℝ) (hb : 0 < b) (z : ℂ) : blowupFiberDensity b z 0 = 0 := by
  unfold blowupFiberDensity
  rw [Complex.normSq_zero, mul_zero, blowupRadialCutoff_deriv_near_zero b 0 hb (half_pos hb)]
  ring

theorem localBlowupCompactTwoForm_fiber_frame (b : ℝ) (hb : 0 < b) (chart : Bool) (z u : ℂ) :
    localBlowupTwoFormCurvePullback (localBlowupCompactTwoForm b) (blowupFiberParameter chart z) u ![1,Complex.I] =
      blowupFiberDensity b z u := by
  rw [localBlowupTwoFormCurvePullback_fiber, localBlowupCompactTwoForm_native_normal_form, realTwoForm_vertical_value]
  by_cases hu : u = 0
  · rw [blowup_radial_angular_vertical_det_zero b (z,u) hu, hu, blowupFiberDensity_zero b hb z]
  · have hη := localBlowupAngularChart_vertical_native chart (z,u) hu
    exact blowup_radial_angular_vertical_det b (z,u) hu _ hη.1 hη.2

/-- Equality of actual pullback covectors in either actual fiber chart, including its zero. -/
theorem localBlowupCompactTwoForm_fiber (b : ℝ) (hb : 0 < b) (chart : Bool) (z u : ℂ) :
    localBlowupTwoFormCurvePullback (localBlowupCompactTwoForm b) (blowupFiberParameter chart z) u =
      blowupFiberDensity b z u • exceptionalComplexArea := by
  apply complexTwoForm_ext_frame
  rw [localBlowupCompactTwoForm_fiber_frame b hb chart z u, ContinuousAlternatingMap.smul_apply,
    exceptionalComplexArea_apply]
  simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
