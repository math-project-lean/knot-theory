import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteFlow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Actual total initial-point/time derivative of the produced global flow. -/
theorem globalFlow_initial_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) {K : NNReal} (hv : LipschitzWith K v)
    (hv1 : ContDiff ℝ 1 v) (q : E) :
    HasFDerivAt (fun z : E × ℝ => ODE.globalSolution v hv z.1 z.2)
      (ContinuousLinearMap.fst ℝ E ℝ +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (v q)) (q,0) := by
  let Φ : E × ℝ → E := fun z => ODE.globalSolution v hv z.1 z.2
  have hΦ := globalSolution_contDiff_finiteOrder v hv (n := 1) le_rfl hv1
  let D := fderiv ℝ Φ (q,0)
  have hD : HasFDerivAt Φ D (q,0) := (hΦ.differentiable (by norm_num) (q,0)).hasFDerivAt
  let A : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  let B : ℝ →L[ℝ] E × ℝ := ContinuousLinearMap.inr ℝ E ℝ
  have hleft : D.comp A = ContinuousLinearMap.id ℝ E := by
    have hh := hD.comp q A.hasFDerivAt
    have hi : HasFDerivAt (fun y : E => y) (D.comp A) q := by
      simpa only [Φ,A,Function.comp_def,ContinuousLinearMap.inl_apply,ODE.globalSolution_zero] using hh
    exact hi.unique (hasFDerivAt_id q)
  have hright : D.comp B = ContinuousLinearMap.toSpanSingleton ℝ (v q) := by
    have hpair : HasFDerivAt (fun t : ℝ => (q,t)) B 0 := by
      convert (hasFDerivAt_const q (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)) using 1 <;> rfl
    have hh := hD.comp 0 hpair
    have ho := (ODE.hasDerivAt_globalSolution v hv q 0).hasFDerivAt
    have hh' : HasFDerivAt (ODE.globalSolution v hv q) (D.comp B) 0 := hh
    simpa only [ODE.globalSolution_zero] using hh'.unique ho
  have heq : D = ContinuousLinearMap.fst ℝ E ℝ +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (v q) := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : z = A z.1 + B z.2 := by ext <;> simp [A,B]
    have ha := congrArg (fun L : E →L[ℝ] E => L z.1) hleft
    have hb := congrArg (fun L : ℝ →L[ℝ] E => L z.2) hright
    change D (A z.1) = z.1 at ha
    change D (B z.2) = z.2 • v q at hb
    change D z = z.1 + z.2 • v q
    calc
      D z = D (A z.1 + B z.2) := congrArg D hz
      _ = D (A z.1) + D (B z.2) := D.map_add _ _
      _ = z.1 + z.2 • v q := by rw [ha,hb]
  exact heq ▸ hD

#print axioms globalFlow_initial_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
