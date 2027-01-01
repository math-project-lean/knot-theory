import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarPositiveInverse
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Actual inverse by reverse flow, with the SAME time coordinate. -/
theorem collarCoordinateFlow4_reverse_formula
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (z : EuclideanSpace ℝ (Fin 4)) :
    ODE.globalSolution v hv (collarCoordinateFlow4 v hv z) (-z.ofLp 0) +
      z.ofLp 0 • normalUnit4 = z := by
  change ODE.globalSolution v hv
    (ODE.globalSolution v hv (z - normalProjection4 z) (z.ofLp 0)) (-z.ofLp 0) + _ = z
  rw [←ODE.globalSolution_add,add_neg_cancel,ODE.globalSolution_zero]
  change z - z.ofLp 0 • normalUnit4 + z.ofLp 0 • normalUnit4 = z
  abel

/-- Once the proven native clock is read back on the actual local inverse,
the inverse is an explicit signed-time flow expression. -/
theorem collarLocalInverse_clock_formula
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))
    (he : (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = collarCoordinateFlow4 v hv)
    (r : EuclideanSpace ℝ (Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (hz : z ∈ e.target)
    (hclock : r z = (e.symm z).ofLp 0) :
    e.symm z = ODE.globalSolution v hv z (-r z) + r z • normalUnit4 := by
  have h := collarCoordinateFlow4_reverse_formula v hv (e.symm z)
  rw [←he,e.right_inv hz,←hclock] at h
  exact h.symm

/-- Reverse trajectory from a positive flow endpoint stays on the SAME
forward trajectory, with the actual translated time, not on a new extension. -/
theorem globalFlow_reverse_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) {K : NNReal} (hv : LipschitzWith K v) (b : E) (t s : ℝ) :
    ODE.globalSolution v hv (ODE.globalSolution v hv b t) s =
      ODE.globalSolution v hv b (t+s) :=
  (ODE.globalSolution_add v hv b t s).symm

#print axioms collarCoordinateFlow4_reverse_formula
#print axioms collarLocalInverse_clock_formula
#print axioms globalFlow_reverse_segment
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
