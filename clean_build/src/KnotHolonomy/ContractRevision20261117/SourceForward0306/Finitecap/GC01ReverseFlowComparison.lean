import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Actual negative-time comparison, using the right-sided ODE for reversed
curves and the real negative vector field. No negative native extension
equality is assumed: agreement is only along the displayed actual trajectory. -/
theorem globalFlow_reverse_eq_of_agree_along
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v w : E → E) {K L : NNReal} (hv : LipschitzWith K v) (hw : LipschitzWith L w)
    (y : E) (T : ℝ)
    (heq : ∀ s ∈ Set.Ico 0 T,
      v (ODE.globalSolution v hv y (-s)) = w (ODE.globalSolution v hv y (-s))) :
    Set.EqOn (fun s => ODE.globalSolution v hv y (-s))
      (fun s => ODE.globalSolution w hw y (-s)) (Set.Icc 0 T) := by
  have hdv (s : ℝ) : HasDerivAt (fun r => ODE.globalSolution v hv y (-r))
      (-v (ODE.globalSolution v hv y (-s))) s := by
    simpa [Function.comp_def] using (ODE.hasDerivAt_globalSolution v hv y (-s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s).neg
  have hdw (s : ℝ) : HasDerivAt (fun r => ODE.globalSolution w hw y (-r))
      (-w (ODE.globalSolution w hw y (-s))) s := by
    simpa [Function.comp_def] using (ODE.hasDerivAt_globalSolution w hw y (-s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s).neg
  apply ODE_solution_unique (v := fun _ z => -w z) (fun _ => hw.neg)
  · exact (continuous_iff_continuousAt.mpr (fun s => (hdv s).continuousAt)).continuousOn
  · intro s hs
    rw [←heq s hs]
    exact (hdv s).hasDerivWithinAt
  · exact (continuous_iff_continuousAt.mpr (fun s => (hdw s).continuousAt)).continuousOn
  · intro s hs
    exact (hdw s).hasDerivWithinAt
  · simp only [neg_zero,ODE.globalSolution_zero]

/-- Signed-time trajectory comparison, with the actual reference trajectory
remaining in the region where two constructed fields agree. -/
theorem globalFlow_eq_of_same_on_trajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v w : E → E) {K L : NNReal} (hv : LipschitzWith K v) (hw : LipschitzWith L w)
    (y : E) (t : ℝ) (C : Set E) (heq : Set.EqOn w v C)
    (hstay : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), ODE.globalSolution v hv y s ∈ C) :
    ODE.globalSolution v hv y t = ODE.globalSolution w hw y t := by
  by_cases ht : 0 ≤ t
  · have hh := globalFlow_eq_of_agree_along w v hw hv y t (by
      intro s hs
      apply (heq (hstay s ?_)).symm
      rw [min_eq_left ht,max_eq_right ht]
      exact ⟨hs.1,hs.2.le⟩)
    exact (hh ⟨ht,le_rfl⟩).symm
  · have ht' : t < 0 := lt_of_not_ge ht
    have hh := globalFlow_reverse_eq_of_agree_along v w hv hw y (-t) (by
      intro s hs
      apply (heq (hstay (-s) ?_)).symm
      rw [min_eq_right ht'.le,max_eq_left ht'.le]
      constructor <;> linarith [hs.1,hs.2])
    have h := hh (show -t ∈ Set.Icc 0 (-t) from ⟨by linarith,le_rfl⟩)
    simpa only [neg_neg] using h

#print axioms globalFlow_reverse_eq_of_agree_along
#print axioms globalFlow_eq_of_same_on_trajectory
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
