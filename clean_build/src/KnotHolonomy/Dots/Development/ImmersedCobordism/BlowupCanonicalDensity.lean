import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalJacobian

/-! # Positive canonical local volume coefficients and their exact transition law

The actual fiber transition is w=lambda*u. Its real Jacobian is not replaced by
its written winding. The positive density below obeys the actual four-dimensional
Jacobian law across both canonical slope charts.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def canonicalBlowupDensity (v : ℂ × ℂ) : ℝ := (1 + Complex.normSq v.1)⁻¹

theorem canonicalBlowupDensity_pos (v : ℂ × ℂ) : 0 < canonicalBlowupDensity v :=
  inv_pos.mpr (sphere_chart_denominator_pos v.1)

theorem canonicalBlowupDensity_smooth : ContDiff ℝ ∞ canonicalBlowupDensity :=
  (contDiff_const.add (complex_normSq_smooth.comp contDiff_fst)).inv
    (fun v => (sphere_chart_denominator_pos v.1).ne')

/-- Exact positive top-degree coefficient transition for the actual base/fiber switch. -/
theorem canonicalBlowupDensity_transition (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    canonicalBlowupDensity v = canonicalBlowupDensity (blowupChartSwitch v) *
      LinearMap.det (fderiv ℝ blowupChartSwitch v).toLinearMap := by
  have hm : Complex.normSq v.1 * Complex.normSq v.1⁻¹ = 1 := by
    rw [← Complex.normSq_mul, mul_inv_cancel₀ hv]
    norm_num
  rw [blowupChartSwitch_real_jacobian v hv]
  change (1 + Complex.normSq v.1)⁻¹ = (1 + Complex.normSq v.1⁻¹)⁻¹ * Complex.normSq v.1⁻¹
  have halg : ∀ A B : ℝ, 0 < 1 + A → 0 < 1 + B → A * B = 1 →
      (1 + A)⁻¹ = (1 + B)⁻¹ * B := by
    intro A B hA hB hAB
    field_simp [hA.ne', hB.ne']
    nlinarith
  exact halg _ _ (sphere_chart_denominator_pos v.1) (sphere_chart_denominator_pos v.1⁻¹) hm

/-- The pulled-back physical Euclidean volume vanishes exactly by the physical radius-square factor. -/
theorem northCanonicalBlowdown_density_factor (v : ℂ × ℂ) :
    LinearMap.det (fderiv ℝ northCanonicalBlowdown v).toLinearMap =
      ‖realBlowdown (northBlowupFrom v)‖ ^ 2 * canonicalBlowupDensity v := by
  rw [northCanonicalBlowdown_real_jacobian, northBlowupFrom_physical_radius_sq, canonicalBlowupDensity]
  field_simp [(sphere_chart_denominator_pos v.1).ne']

theorem southCanonicalBlowdown_density_factor (v : ℂ × ℂ) :
    LinearMap.det (fderiv ℝ southCanonicalBlowdown v).toLinearMap =
      ‖realBlowdown (southBlowupFrom v)‖ ^ 2 * canonicalBlowupDensity v := by
  rw [southCanonicalBlowdown_real_jacobian, southBlowupFrom_physical_radius_sq, canonicalBlowupDensity]
  field_simp [(sphere_chart_denominator_pos v.1).ne']

end KnotHolonomy.Dots.Development.ImmersedCobordism
