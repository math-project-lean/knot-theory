import KnotHolonomy.ContractRevision20261030.TimeL2DominatedLimit
import KnotHolonomy.ContractRevision20261030.TimeTailCutoffGeometry
import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure

/-! Removal of only the far cutoff, on the ORIGINAL positive-time
carrier and measure. The fixed tail cutoff and its derivative are
retained. All convergence inputs are proved for the actual cutoff family
and every same L2 field; compact support of the field is not assumed.
SOURCE_ONLY pending kernel verification. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace KnotHolonomy.ContractRevision20261030.TimeTailL2Limit
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261030.TimeL2DominatedLimit
open KnotHolonomy.ContractRevision20261030.TimeTailCutoffGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem positiveTime_memLp_scalar_mul (f : Completion.PositiveTime → E)
    (hf : MemLp f 2 nativeEndTailTimeMeasure) (chi : ℝ → ℝ)
    (hchi : Continuous chi) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ t, |chi t| ≤ C) :
    MemLp (fun t : Completion.PositiveTime => chi t.val • f t) 2 nativeEndTailTimeMeasure := by
  apply (hf.const_smul C).of_le
    ((hchi.comp continuous_subtype_val).aestronglyMeasurable.smul hf.aestronglyMeasurable)
  filter_upwards with t
  change ‖chi t.val • f t‖ ≤ ‖C • f t‖
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using
    mul_le_mul_of_nonneg_right (hbound t.val) (norm_nonneg (f t))

theorem positiveTime_tail_cutoff_value_norm_tendsto (R : ℕ)
    (f : Completion.PositiveTime → E) (hf : MemLp f 2 nativeEndTailTimeMeasure) :
    Tendsto (fun n => (eLpNorm (fun t : Completion.PositiveTime =>
      compactTimeTailCutoff R n t.val • f t) 2 nativeEndTailTimeMeasure).toReal) atTop
      (𝓝 (eLpNorm (fun t : Completion.PositiveTime => timeTailCutoff R t.val • f t)
        2 nativeEndTailTimeMeasure).toReal) := by
  have hm (n : ℕ) := positiveTime_memLp_scalar_mul f hf (compactTimeTailCutoff R n)
    (compactTimeTailCutoff_contDiff R n).continuous 1 zero_le_one (fun t => by
      rw [abs_of_nonneg (compactTimeTailCutoff_bounds R n t).1]
      exact (compactTimeTailCutoff_bounds R n t).2)
  have hl := positiveTime_memLp_scalar_mul f hf (timeTailCutoff R)
    (timeTailCutoff_contDiff R).continuous 1 zero_le_one (fun t => by
      rw [abs_of_nonneg (timeTailCutoff_bounds R t).1]
      exact (timeTailCutoff_bounds R t).2)
  apply l2_norm_toReal_tendsto_of_dominated_eventually_eq nativeEndTailTimeMeasure
    (fun (n : ℕ) (t : Completion.PositiveTime) => compactTimeTailCutoff R n t.val • f t)
    (fun t => timeTailCutoff R t.val • f t) f hm hl hf
  · intro n
    filter_upwards with t
    have hn := compactTimeTailCutoff_bounds R n t.val
    have hR := timeTailCutoff_bounds R t.val
    have ha : |compactTimeTailCutoff R n t.val-timeTailCutoff R t.val| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg (f t))).trans_eq (one_mul _)
  · filter_upwards with t
    filter_upwards [compactTimeTailCutoff_eventually_eq R t.val] with n hn
    rw [hn.1]

theorem positiveTime_tail_cutoff_deriv_norm_tendsto (R : ℕ)
    (f : Completion.PositiveTime → E) (hf : MemLp f 2 nativeEndTailTimeMeasure) :
    Tendsto (fun n => (eLpNorm (fun t : Completion.PositiveTime =>
      deriv (compactTimeTailCutoff R n) t.val • f t) 2 nativeEndTailTimeMeasure).toReal) atTop
      (𝓝 (eLpNorm (fun t : Completion.PositiveTime => deriv (timeTailCutoff R) t.val • f t)
        2 nativeEndTailTimeMeasure).toReal) := by
  obtain ⟨B,hB,hR,hN⟩ := exists_timeTailCutoff_deriv_bounds
  have h2B : 0 ≤ 2*B := mul_nonneg (by norm_num) hB
  have h3B : 0 ≤ 3*B := mul_nonneg (by norm_num) hB
  have hm (n : ℕ) := positiveTime_memLp_scalar_mul f hf (deriv (compactTimeTailCutoff R n))
    ((compactTimeTailCutoff_contDiff R n).continuous_deriv (by simp)) (2*B) h2B (hN R n)
  have hl := positiveTime_memLp_scalar_mul f hf (deriv (timeTailCutoff R))
    ((timeTailCutoff_contDiff R).continuous_deriv (by simp)) B hB (hR R)
  apply l2_norm_toReal_tendsto_of_dominated_eventually_eq nativeEndTailTimeMeasure
    (fun (n : ℕ) (t : Completion.PositiveTime) => deriv (compactTimeTailCutoff R n) t.val • f t)
    (fun t => deriv (timeTailCutoff R) t.val • f t) ((3*B) • f) hm hl (hf.const_smul (3*B))
  · intro n
    filter_upwards with t
    have ha : |deriv (compactTimeTailCutoff R n) t.val-deriv (timeTailCutoff R) t.val| ≤ 3*B := by
      have htri : |deriv (compactTimeTailCutoff R n) t.val-deriv (timeTailCutoff R) t.val| ≤
          |deriv (compactTimeTailCutoff R n) t.val|+|deriv (timeTailCutoff R) t.val| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
          (deriv (compactTimeTailCutoff R n) t.val) (-deriv (timeTailCutoff R) t.val)
      have h := htri.trans (add_le_add (hN R n t.val) (hR R t.val))
      linarith
    rw [← sub_smul]
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg h3B] using
      mul_le_mul_of_nonneg_right ha (norm_nonneg (f t))
  · filter_upwards with t
    filter_upwards [compactTimeTailCutoff_eventually_eq R t.val] with n hn
    rw [hn.2]

/-- Only the concrete compact-cutoff estimates are passed to this
receiver. The actual caller supplies them from the same original shifted
graph energy theorem and physical source identity. -/
theorem positiveTime_tail_energy_of_compact (R : ℕ) (c : ℝ)
    (U Q : Completion.PositiveTime → E)
    (hU : MemLp U 2 nativeEndTailTimeMeasure) (hQ : MemLp Q 2 nativeEndTailTimeMeasure)
    (henergy : ∀ n : ℕ,
      c * (eLpNorm (fun t : Completion.PositiveTime => compactTimeTailCutoff R n t.val • U t)
        2 nativeEndTailTimeMeasure).toReal ≤
      (eLpNorm (fun t : Completion.PositiveTime => compactTimeTailCutoff R n t.val • Q t)
        2 nativeEndTailTimeMeasure).toReal +
      (eLpNorm (fun t : Completion.PositiveTime => deriv (compactTimeTailCutoff R n) t.val • U t)
        2 nativeEndTailTimeMeasure).toReal) :
    c * (eLpNorm (fun t : Completion.PositiveTime => timeTailCutoff R t.val • U t)
      2 nativeEndTailTimeMeasure).toReal ≤
    (eLpNorm (fun t : Completion.PositiveTime => timeTailCutoff R t.val • Q t)
      2 nativeEndTailTimeMeasure).toReal +
    (eLpNorm (fun t : Completion.PositiveTime => deriv (timeTailCutoff R) t.val • U t)
      2 nativeEndTailTimeMeasure).toReal := by
  exact le_of_tendsto_of_tendsto'
    ((positiveTime_tail_cutoff_value_norm_tendsto R U hU).const_mul c)
    ((positiveTime_tail_cutoff_value_norm_tendsto R Q hQ).add
      (positiveTime_tail_cutoff_deriv_norm_tendsto R U hU)) henergy

#print axioms positiveTime_memLp_scalar_mul
#print axioms positiveTime_tail_cutoff_value_norm_tendsto
#print axioms positiveTime_tail_cutoff_deriv_norm_tendsto
#print axioms positiveTime_tail_energy_of_compact
end KnotHolonomy.ContractRevision20261030.TimeTailL2Limit
end
