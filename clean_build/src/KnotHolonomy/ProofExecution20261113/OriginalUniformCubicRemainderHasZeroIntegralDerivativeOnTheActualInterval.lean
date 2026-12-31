import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.ConcretePhase
import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 6900000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformCubicRemainderHasZeroIntegralDerivativeOnTheActualInterval

theorem a_uniform_third_order_bound_on_a_finite_measure_space_suffices_at_every_point_even_at_an_endpoint :
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (J : Set ℝ) (u : ℝ) (D : ℝ → X → ℝ), u ∈ J →
    (∀ t ∈ J, Integrable (D t) μ) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[J] u, ∀ p, |D t p| ≤ C * |t - u| ^ 3) →
    HasDerivWithinAt (fun t => ∫ p, D t p ∂μ) 0 J u := by
  intro X _ μ _ J u D hu hint hbound
  obtain ⟨C, _, hC⟩ := hbound
  have hzero : D u = fun _ => 0 := by
    funext p
    have hp := hC.self_of_nhdsWithin hu p
    simpa using hp
  have hz : (∫ p, D u p ∂μ) = 0 := by rw [hzero, integral_zero]
  let g : ℝ → ℝ := fun t => μ.real univ * (C * |t - u| ^ 2)
  have hg : Continuous g := by
    unfold g
    exact continuous_const.mul (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow 2))
  have hg0 : Tendsto g (𝓝[J \ {u}] u) (𝓝 0) := by
    have hgu : g u = 0 := by simp [g]
    rw [← hgu]
    exact hg.continuousWithinAt
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine squeeze_zero_norm' ?_ hg0
  have hC' := hC.filter_mono (nhdsWithin_mono u (show J \ {u} ⊆ J from fun _ h => h.1))
  filter_upwards [self_mem_nhdsWithin, hC'] with t ht hpt
  have hne : t ≠ u := ht.2
  have hp : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [slope_def_field, hz, sub_zero, norm_div, Real.norm_eq_abs (t - u)]
  apply (div_le_iff₀ hp).mpr
  calc
    ‖∫ p, D t p ∂μ‖ ≤ ∫ p, ‖D t p‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _p : X, C * |t - u| ^ 3 ∂μ :=
      integral_mono (hint t ht.1).norm (integrable_const _) (fun p => by
        rw [Real.norm_eq_abs]
        exact hpt p)
    _ = g t * |t - u| := by
      rw [integral_const, smul_eq_mul]
      unfold g
      ring

end KnotHolonomy.ProofExecution20261113.OriginalUniformCubicRemainderHasZeroIntegralDerivativeOnTheActualInterval
