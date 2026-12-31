import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalTransitionEnergy

/-! Actual integrability and the full positive-radius logarithmic energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped Interval ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff

theorem cutoffSlope_eq_zero_below {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h : r ≤ Real.exp (-2 * L)) : cutoffSlope L r = 0 := by
  have hl := (Real.log_le_iff_le_exp hr).mpr h
  have hs : logScale L r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  simp only [cutoffSlope, transitionDerivative_eq_zero_of_nonpos hs, zero_div]

theorem cutoffSlope_eq_zero_above {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h : Real.exp (-L) ≤ r) : cutoffSlope L r = 0 := by
  have hl := (Real.le_log_iff_exp_le hr).mpr h
  have hs : 1 ≤ logScale L r := by apply (le_div_iff₀ hL).mpr; linarith
  simp only [cutoffSlope, transitionDerivative_eq_zero_of_one_le hs, zero_div]

/-- The radial density uses only positive radii. -/
def radialEnergy (L r : ℝ) : ℝ := if 0 < r then r * cutoffSlope L r ^ 2 else 0

theorem radialEnergy_nonneg (L r : ℝ) : 0 ≤ radialEnergy L r := by
  by_cases hr : 0 < r
  · simp only [radialEnergy, ite_eq_left hr]
    exact mul_nonneg hr.le (sq_nonneg _)
  · simp [radialEnergy, hr]

theorem radialEnergy_support {L : ℝ} (hL : 0 < L) :
    Function.support (radialEnergy L) ⊆ Ioo (Real.exp (-2 * L)) (Real.exp (-L)) := by
  intro r hr
  have hp : 0 < r := by
    by_contra h
    exact hr (by simp [radialEnergy, h])
  constructor
  · by_contra h
    exact hr (by simp [radialEnergy, hp, cutoffSlope_eq_zero_below hL hp (le_of_not_gt h)])
  · by_contra h
    exact hr (by simp [radialEnergy, hp, cutoffSlope_eq_zero_above hL hp (le_of_not_gt h)])

theorem cutoffSlope_continuousOn_positive {L : ℝ} (hL : 0 < L) :
    ContinuousOn (cutoffSlope L) (Ioi 0) := by
  apply (transitionDerivative_continuous.continuousOn.comp
    ((Real.continuousOn_log.mono (fun r hr => ne_of_gt hr)).add continuousOn_const |>.div_const L)
    (fun _ _ => mem_univ _)).div (continuousOn_const.mul continuousOn_id)
    (fun r hr => mul_ne_zero hL.ne' (ne_of_gt hr))

theorem radialEnergy_integrable {L : ℝ} (hL : 0 < L) : Integrable (radialEnergy L) := by
  have hp : Icc (Real.exp (-2 * L)) (Real.exp (-L)) ⊆ Ioi 0 :=
    fun _ hr => (Real.exp_pos _).trans_le hr.1
  have hc : ContinuousOn (radialEnergy L) (Icc (Real.exp (-2 * L)) (Real.exp (-L))) := by
    apply (continuousOn_id.mul ((cutoffSlope_continuousOn_positive hL).mono hp |>.pow 2)).congr
    intro r hr
    exact ite_eq_left (hp hr)
  exact (integrableOn_iff_integrable_of_support_subset
    ((radialEnergy_support hL).trans Ioo_subset_Icc_self)).mp hc.integrableOn_Icc

theorem radialEnergy_integral {L : ℝ} (hL : 0 < L) :
    (∫ r : ℝ, radialEnergy L r) = transitionEnergy / L := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
    ((radialEnergy_support hL).trans Ioo_subset_Ioc_self)]
  rw [← cutoffSlope_annular_energy hL]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (Real.exp_le_exp.mpr (by linarith : -2*L ≤ -L))] at hr
  simp [radialEnergy, (Real.exp_pos _).trans_le hr.1]

/-- Exact nonnegative energy over all positive radii, with actual finite integrability. -/
theorem cutoffSlope_radial_lintegral {L : ℝ} (hL : 0 < L) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (cutoffSlope L r ^ 2)) =
      ENNReal.ofReal (transitionEnergy / L) := by
  have he : (Ioi (0 : ℝ)).indicator
      (fun r => ENNReal.ofReal r * ENNReal.ofReal (cutoffSlope L r ^ 2)) =
      fun r => ENNReal.ofReal (radialEnergy L r) := by
    funext r
    by_cases hr : 0 < r
    · simp [radialEnergy, hr, ENNReal.ofReal_mul hr.le]
    · simp [radialEnergy, hr]
  rw [← lintegral_indicator measurableSet_Ioi, he,
    ← ofReal_integral_eq_lintegral_ofReal (radialEnergy_integrable hL)
      (Eventually.of_forall (radialEnergy_nonneg L)), radialEnergy_integral hL]

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
