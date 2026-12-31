import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalCurvatureCoordinates

/-! # Actual reciprocal pullback law for the two local connection forms -/
noncomputable section
open Set Function Filter
open scoped ComplexConjugate ContDiff Topology
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem tautologicalLocalConnectionForm_complex (z h : ℂ) :
    tautologicalLocalConnectionForm z h = (star z * h).im / (1 + Complex.normSq z) := by
  change (1 + Complex.normSq z)⁻¹ * (z.re * h.im - z.im * h.re) = _
  simp [Complex.mul_im]
  ring

theorem tautologicalLocalConnectionForm_logarithmic (z h : ℂ) (hz : z ≠ 0) :
    tautologicalLocalConnectionForm z h =
      (Complex.normSq z / (1 + Complex.normSq z)) * (h / z).im := by
  have he : star z * h = (Complex.normSq z : ℂ) * (h / z) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    field_simp [hz]
  rw [tautologicalLocalConnectionForm_complex, he]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

def tautologicalReciprocalDifferential (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (-(z ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℂ

theorem tautologicalReciprocal_hasFDerivAt (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => w⁻¹) (tautologicalReciprocalDifferential z) z := by
  convert! (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ using 1
  apply ContinuousLinearMap.ext
  intro h
  change -(z ^ 2)⁻¹ * h = h * -(z ^ 2)⁻¹
  ring

theorem tautologicalReciprocal_logarithmic (z h : ℂ) (hz : z ≠ 0) :
    tautologicalReciprocalDifferential z h / z⁻¹ = -(h / z) := by
  change (-(z ^ 2)⁻¹ * h) / z⁻¹ = -(h / z)
  field_simp [hz]

/-- Pullback from the south parameter mu=1/lambda subtracts d(arg lambda). -/
theorem tautological_connection_reciprocal_pullback (z h : ℂ) (hz : z ≠ 0) :
    tautologicalLocalConnectionForm z⁻¹ (tautologicalReciprocalDifferential z h) =
      tautologicalLocalConnectionForm z h - (h / z).im := by
  rw [tautologicalLocalConnectionForm_logarithmic _ _ (inv_ne_zero hz),
    tautologicalLocalConnectionForm_logarithmic z h hz,
    tautologicalReciprocal_logarithmic z h hz, Complex.neg_im, Complex.normSq_inv]
  have hq : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  field_simp [hq, (sphere_chart_denominator_pos z).ne']
  rw [add_comm (Complex.normSq z) 1,
    mul_div_cancel_right₀ _ (sphere_chart_denominator_pos z).ne']
  ring

theorem tautological_connection_actual_chart_pullback (z h : ℂ) (hz : z ≠ 0) :
    tautologicalLocalConnectionForm z⁻¹ ((fderiv ℝ (fun w : ℂ => w⁻¹) z) h) =
      tautologicalLocalConnectionForm z h - (h / z).im := by
  rw [(tautologicalReciprocal_hasFDerivAt z hz).fderiv]
  exact tautological_connection_reciprocal_pullback z h hz

/-- The same law for the literal northern-to-southern sphere chart objects. -/
theorem tautological_connection_north_south_charts (z h : ℂ) (hz : z ≠ 0) :
    tautologicalLocalConnectionForm (southSphereChart (northSphereChart.symm z))
      ((fderiv ℝ (fun w => southSphereChart (northSphereChart.symm w)) z) h) =
      tautologicalLocalConnectionForm z h - (h / z).im := by
  have hU : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne.preimage continuous_id
  have he : (fun w => southSlope (northSphere w)) =ᶠ[𝓝 z] (fun w : ℂ => w⁻¹) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact southSlope_northSphere w hw
  change tautologicalLocalConnectionForm (southSlope (northSphere z))
    ((fderiv ℝ (fun w => southSlope (northSphere w)) z) h) = _
  rw [southSlope_northSphere z hz, he.fderiv_eq]
  exact tautological_connection_actual_chart_pullback z h hz

/-- The reverse uses the actual southern-to-northern chart objects with the same reciprocal formula. -/
theorem tautological_connection_south_north_charts (z h : ℂ) (hz : z ≠ 0) :
    tautologicalLocalConnectionForm (northSphereChart (southSphereChart.symm z))
      ((fderiv ℝ (fun w => northSphereChart (southSphereChart.symm w)) z) h) =
      tautologicalLocalConnectionForm z h - (h / z).im := by
  have hU : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne.preimage continuous_id
  have he : (fun w => northSlope (southSphere w)) =ᶠ[𝓝 z] (fun w : ℂ => w⁻¹) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact northSlope_southSphere w hw
  change tautologicalLocalConnectionForm (northSlope (southSphere z))
    ((fderiv ℝ (fun w => northSlope (southSphere w)) z) h) = _
  rw [northSlope_southSphere z hz, he.fderiv_eq]
  exact tautological_connection_actual_chart_pullback z h hz

end KnotHolonomy.Dots.Development.ImmersedCobordism
