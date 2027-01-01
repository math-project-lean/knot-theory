import P036OriginalCoreJetNorm

/-! Dominated convergence in the literal L2 spaces used by every old
finite jet slot. This is a general analytic lemma, later applied to the
actual compact cutoff sequence, not a supplied density premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
universe u v

theorem toLp_tendsto_of_dominated_sq
    {α : Type u} {E : Type v} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (bound : α → ℝ) (hbound : Integrable bound μ)
    (hdom : ∀ n, ∀ᵐ q ∂μ, ‖f n q - g q‖ ^ 2 ≤ bound q)
    (hconv : ∀ᵐ q ∂μ, Tendsto (fun n => f n q) atTop (𝓝 (g q))) :
    Tendsto (fun n => MemLp.toLp (f n) (hf n)) atTop (𝓝 (MemLp.toLp g hg)) := by
  have hI : Tendsto (fun n => ∫ q, ‖f n q - g q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence
      (F := fun n q => ‖f n q - g q‖ ^ 2) (f := fun _ => (0 : ℝ)) bound
      (fun n => ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2)
      hbound
      (fun n => (hdom n).mono (fun q hq => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f n q-g q‖)] using hq))
      (hconv.mono (fun q hq => by
        have hgq : Tendsto (fun _ : ℕ => g q) atTop (𝓝 (g q)) := tendsto_const_nhds
        simpa using ((hq.sub hgq).norm.pow 2)))
    simpa using hh
  have hnorm (n : ℕ) :
      ‖MemLp.toLp (f n) (hf n) - MemLp.toLp g hg‖ ^ 2 = ∫ q, ‖f n q - g q‖ ^ 2 ∂μ := by
    rw [← MemLp.toLp_sub (hf n) hg]
    exact KnotHolonomy.P036OriginalCoreJetNorm.toLp_norm_sq_integral _ ((hf n).sub hg)
  have hsq : Tendsto (fun n => ‖MemLp.toLp (f n) (hf n) - MemLp.toLp g hg‖ ^ 2)
      atTop (𝓝 0) := by simpa only [hnorm] using hI
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs

#print axioms toLp_tendsto_of_dominated_sq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
