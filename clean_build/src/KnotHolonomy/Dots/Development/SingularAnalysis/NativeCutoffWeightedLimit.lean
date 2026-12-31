import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffLimits

/-! Actual logarithmic cutoff value convergence against every integrable
coefficient weight on the genuine native cone measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open ReferenceConnection SphereIntegration

/-- The actual cutoff error disappears against arbitrary integrable weights.
This is a value convergence result, with no unproved domain-density conclusion. -/
theorem nativeCutoff_weighted_error_tendsto (K : Representative) (nu : ℝ)
    (w : Complement K → ℝ) (hw : Integrable w (patchedConeMeasure K nu)) :
    Tendsto (fun n : ℕ => ∫ p, nativeCutoffError K (nativeCutoffWidth K n) p ^ 2 * w p
      ∂patchedConeMeasure K nu) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun p => nativeCutoffError K (nativeCutoffWidth K n) p ^ 2 * w p) (patchedConeMeasure K nu) :=
    ((nativeCutoffError_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le).continuous.pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  have hb (n : ℕ) (p : Complement K) :
      ‖nativeCutoffError K (nativeCutoffWidth K n) p ^ 2 * w p‖ ≤ ‖w p‖ := by
    rw [norm_mul]
    have he : ‖nativeCutoffError K (nativeCutoffWidth K n) p ^ 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h := nativeCutoffError_range K (nativeCutoffWidth K n) p
      nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (w p))
  have hl (p : Complement K) :
      Tendsto (fun n : ℕ => nativeCutoffError K (nativeCutoffWidth K n) p ^ 2 * w p) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(nativeCutoffWidth_tendsto K).eventually (nativeCutoff_eventually_one K p)] with n hn
    simp [nativeCutoffError,hn]
  simpa using tendsto_integral_filter_of_dominated_convergence (fun p : Complement K => ‖w p‖)
    (Eventually.of_forall hm) (Eventually.of_forall (fun n => Eventually.of_forall (hb n)))
    hw.norm (Eventually.of_forall hl)

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
