import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteFlow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Two actual global Euclidean flows agree up to T when the second flow
traverses a region where the two vector fields agree. No global equality,
common all-orders extension, or common all-orders existence time is assumed. -/
theorem globalFlow_eq_of_agree_along
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v w : E → E) {K L : NNReal} (hv : LipschitzWith K v) (hw : LipschitzWith L w)
    (y : E) (T : ℝ)
    (heq : ∀ t ∈ Set.Ico 0 T,
      w (ODE.globalSolution w hw y t) = v (ODE.globalSolution w hw y t)) :
    Set.EqOn (ODE.globalSolution v hv y) (ODE.globalSolution w hw y) (Set.Icc 0 T) := by
  apply ODE_solution_unique (v := fun _ => v) (fun _ => hv)
  · exact continuous_iff_continuousAt.mpr (fun t => (ODE.hasDerivAt_globalSolution v hv y t).continuousAt) |>.continuousOn
  · intro t ht
    exact (ODE.hasDerivAt_globalSolution v hv y t).hasDerivWithinAt
  · exact continuous_iff_continuousAt.mpr (fun t => (ODE.hasDerivAt_globalSolution w hw y t).continuousAt) |>.continuousOn
  · intro t ht
    rw [← heq t ht]
    exact (ODE.hasDerivAt_globalSolution w hw y t).hasDerivWithinAt
  · simp only [ODE.globalSolution_zero]

/-- Region-valued version, for the halfspace overlap of two finite reflection
extensions. Membership is a separately proved flow-box obligation. -/
theorem globalFlow_eq_on_overlap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v w : E → E) {K L : NNReal} (hv : LipschitzWith K v) (hw : LipschitzWith L w)
    (y : E) (T : ℝ) (S : Set E) (heq : Set.EqOn w v S)
    (hstay : ∀ t ∈ Set.Ico 0 T, ODE.globalSolution w hw y t ∈ S) :
    Set.EqOn (ODE.globalSolution v hv y) (ODE.globalSolution w hw y) (Set.Icc 0 T) :=
  globalFlow_eq_of_agree_along v w hv hw y T (fun t ht => heq (hstay t ht))

#print axioms globalFlow_eq_of_agree_along
#print axioms globalFlow_eq_on_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
