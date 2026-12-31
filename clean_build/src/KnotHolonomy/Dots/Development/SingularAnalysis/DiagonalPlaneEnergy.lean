import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalRadialEnergy
import KnotHolonomy.Dots.Development.SphereIntegration.NormalPolarMeasure

/-! Genuine two-dimensional logarithmic cutoff energy and its vanishing limit.
The polar Jacobian is supplied by the actual Euclidean E2 volume theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
open KnotHolonomy.Dots.SharedGeometry
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open SphereIntegration

/-- The actual normal-cone cutoff energy coefficient in the unchanged E2 carrier. -/
def planeEnergy (L : ℝ) (z : E2) : ℝ := cutoffSlope L ‖z‖ ^ 2

theorem cutoffSlope_measurable (L : ℝ) : Measurable (cutoffSlope L) :=
  (transitionDerivative_continuous.measurable.comp
    ((Real.measurable_log.add measurable_const).div_const L)).div (measurable_const.mul measurable_id)

theorem planeEnergy_measurable (L : ℝ) : Measurable (planeEnergy L) :=
  ((cutoffSlope_measurable L).comp measurable_norm).pow_const 2

theorem planeEnergy_nonneg (L : ℝ) (z : E2) : 0 ≤ planeEnergy L z := sq_nonneg _

/-- The full ordinary E2 energy is exactly 2pi times the proved radial energy. -/
theorem planeEnergy_lintegral {L : ℝ} (hL : 0 < L) :
    (∫⁻ z : E2, ENNReal.ofReal (planeEnergy L z)) =
      ENNReal.ofReal (2 * Real.pi * transitionEnergy / L) := by
  rw [normal_lintegral_polar]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * ENNReal.ofReal (planeEnergy L (normalPolarMap p))
      ∂(volume : Measure ℝ).prod volume) = _
  rw [← Measure.prod_restrict, lintegral_prod]
  · have he : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ theta in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * ENNReal.ofReal (planeEnergy L (normalPolarMap (r, theta)))) =
        ENNReal.ofReal (2 * Real.pi) *
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (cutoffSlope L r ^ 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change 0 < r at hr
      simp only [planeEnergy, normalPolarMap_norm, abs_of_pos hr, lintegral_const]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      have hangle : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [hangle]
      ring
    rw [he, cutoffSlope_radial_lintegral hL, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1
    ring
  · exact (measurable_fst.ennreal_ofReal.mul
      ((planeEnergy_measurable L).comp normalPolarMap_continuous.measurable).ennreal_ofReal).aemeasurable

theorem planeEnergy_integrable {L : ℝ} (hL : 0 < L) : Integrable (planeEnergy L) := by
  refine ⟨(planeEnergy_measurable L).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (planeEnergy_nonneg L)), planeEnergy_lintegral hL]
  exact ENNReal.ofReal_lt_top

theorem planeEnergy_integral {L : ℝ} (hL : 0 < L) :
    (∫ z : E2, planeEnergy L z) = 2 * Real.pi * transitionEnergy / L := by
  have he := planeEnergy_lintegral hL
  rw [← ofReal_integral_eq_lintegral_ofReal (planeEnergy_integrable hL)
    (Eventually.of_forall (planeEnergy_nonneg L))] at he
  have hn : 0 ≤ 2 * Real.pi * transitionEnergy / L := by
    exact div_nonneg (mul_nonneg (by positivity) transitionEnergy_nonneg) hL.le
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (planeEnergy_nonneg L)),
    ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal he

/-- The statement concerns the literal Frechet differential and actual cone cometric. -/
theorem planeCutoff_energy_integral {L : ℝ} (hL : 0 < L) (nu : ℝ) :
    (∫ z : E2, NormalCone.cometric nu z (fderiv ℝ (planeCutoff L) z)
      (fderiv ℝ (planeCutoff L) z)) = 2 * Real.pi * transitionEnergy / L := by
  simp_rw [planeCutoff_cometric hL]
  exact planeEnergy_integral hL

/-- The genuine normal-plane first-order energy tends to zero as the logarithmic width grows. -/
theorem planeEnergy_tendsto_zero :
    Tendsto (fun L : ℝ => ∫ z : E2, planeEnergy L z) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => (2 * Real.pi * transitionEnergy) * L⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * Real.pi * transitionEnergy)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [planeEnergy_integral hL, div_eq_mul_inv]

/-- The derivative energy is supported strictly inside the shrinking outer disk. -/
theorem planeEnergy_support {L : ℝ} (hL : 0 < L) :
    Function.support (planeEnergy L) ⊆ Metric.ball (0 : E2) (Real.exp (-L)) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  by_contra h
  have hle : Real.exp (-L) ≤ ‖z‖ := le_of_not_gt h
  have hp : 0 < ‖z‖ := (Real.exp_pos _).trans_le hle
  exact hz (by simp [planeEnergy, cutoffSlope_eq_zero_above hL hp hle])

/-- Integrability is established for the literal normal-cone differential energy. -/
theorem planeCutoff_energy_integrable {L : ℝ} (hL : 0 < L) (nu : ℝ) :
    Integrable (fun z : E2 => NormalCone.cometric nu z (fderiv ℝ (planeCutoff L) z)
      (fderiv ℝ (planeCutoff L) z)) := by
  simp_rw [planeCutoff_cometric hL]
  exact planeEnergy_integrable hL

theorem cutoffError_energy_integral {L : ℝ} (hL : 0 < L) (nu : ℝ) :
    (∫ z : E2, NormalCone.cometric nu z (fderiv ℝ (cutoffError L) z)
      (fderiv ℝ (cutoffError L) z)) = 2 * Real.pi * transitionEnergy / L := by
  simp_rw [cutoffError_cometric hL]
  exact planeEnergy_integral hL

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
