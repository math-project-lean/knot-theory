import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoffDifferential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The fixed smooth transition has genuine finite derivative energy. The
logarithmic radial substitution is proved on the actual annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff

theorem transitionDerivative_eq_zero_of_lt_zero {s : ℝ} (hs : s < 0) :
    transitionDerivative s = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  exact he.deriv_eq.trans (deriv_const s 0)

theorem transitionDerivative_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) :
    transitionDerivative s = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  exact he.deriv_eq.trans (deriv_const s 1)

theorem transitionDerivative_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    transitionDerivative s = 0 := by
  have he : EqOn transitionDerivative (fun _ => (0 : ℝ)) (Iio 0) :=
    fun _ h => transitionDerivative_eq_zero_of_lt_zero h
  exact he.closure transitionDerivative_continuous continuous_const (by simpa using hs)

theorem transitionDerivative_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    transitionDerivative s = 0 := by
  have he : EqOn transitionDerivative (fun _ => (0 : ℝ)) (Ioi 1) :=
    fun _ h => transitionDerivative_eq_zero_of_one_lt h
  exact he.closure transitionDerivative_continuous continuous_const (by simpa using hs)

theorem transitionDerivative_support : Function.support transitionDerivative ⊆ Ioo 0 1 := by
  intro s hs
  constructor
  · by_contra h
    exact hs (transitionDerivative_eq_zero_of_nonpos (le_of_not_gt h))
  · by_contra h
    exact hs (transitionDerivative_eq_zero_of_one_le (le_of_not_gt h))

theorem transitionDerivative_hasCompactSupport : HasCompactSupport transitionDerivative := by
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (transitionDerivative_support.trans Ioo_subset_Icc_self) isClosed_Icc)

/-- This real number is the finite ordinary derivative energy of the fixed transition. -/
def transitionEnergy : ℝ := ∫ s : ℝ, transitionDerivative s ^ 2

theorem transitionEnergy_integrable : Integrable (fun s : ℝ => transitionDerivative s ^ 2) :=
  (transitionDerivative_continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa only [pow_two, Pi.mul_apply] using (transitionDerivative_hasCompactSupport.mul_right (f' := transitionDerivative)))

theorem transitionEnergy_nonneg : 0 ≤ transitionEnergy :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem transitionEnergy_interval : transitionEnergy = ∫ s in (0 : ℝ)..1, transitionDerivative s ^ 2 := by
  apply (intervalIntegral.integral_eq_integral_of_support_subset ?_).symm
  intro s hs
  have ht : transitionDerivative s ≠ 0 := by simpa only [Function.mem_support, ne_eq, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] using hs
  exact ⟨(transitionDerivative_support ht).1, (transitionDerivative_support ht).2.le⟩

/-- Actual derivative of the logarithmic annulus coordinate, at positive radii. -/
theorem logScale_hasDerivAt (L : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (logScale L) (1 / (L * r)) r := by
  convert ((Real.hasDerivAt_log hr.ne').add_const (2 * L)).div_const L using 1
  · rfl
  · simp [div_eq_mul_inv, mul_comm]

/-- Exact scalar radial energy on the transition annulus. No totalized derivative is substituted. -/
theorem cutoffSlope_annular_energy {L : ℝ} (hL : 0 < L) :
    (∫ r in Real.exp (-2 * L)..Real.exp (-L), r * cutoffSlope L r ^ 2) = transitionEnergy / L := by
  have hab : Real.exp (-2 * L) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
  have hp : ∀ r ∈ uIcc (Real.exp (-2 * L)) (Real.exp (-L)), 0 < r := by
    intro r hr
    rw [uIcc_of_le hab] at hr
    exact (Real.exp_pos _).trans_le hr.1
  have hc : ContinuousOn (fun r : ℝ => 1 / (L * r)) (uIcc (Real.exp (-2 * L)) (Real.exp (-L))) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun r hr => mul_ne_zero hL.ne' (hp r hr).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun r hr => logScale_hasDerivAt L (hp r hr)) hc (transitionDerivative_continuous.pow 2)
  have hlo : logScale L (Real.exp (-2 * L)) = 0 := by simp [logScale, Real.log_exp]
  have hhi : logScale L (Real.exp (-L)) = 1 := by simp [logScale, Real.log_exp]; field_simp; ring
  rw [hlo, hhi] at hsub
  change (∫ x in Real.exp (-2 * L)..Real.exp (-L), transitionDerivative (logScale L x)^2 * (1 / (L*x))) = (∫ x in (0:ℝ)..1, transitionDerivative x^2) at hsub
  rw [← transitionEnergy_interval] at hsub
  calc
    _ = ∫ r in Real.exp (-2 * L)..Real.exp (-L),
        L⁻¹ * ((transitionDerivative (logScale L r) ^ 2) * (1 / (L * r))) := by
      apply intervalIntegral.integral_congr
      intro r hr
      dsimp [cutoffSlope]
      field_simp
    _ = L⁻¹ * transitionEnergy := by rw [intervalIntegral.integral_const_mul]; exact congrArg (fun x => L⁻¹ * x) hsub
    _ = _ := by rw [div_eq_mul_inv]; ring

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
