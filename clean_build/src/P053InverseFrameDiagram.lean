import P053SignedTensorDescent

/-! Exact tensor readback across two actual physical frames and one
coordinate derivative. This is an algebraic lemma; callers supply the
original geometric frame and derivative identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 60000
namespace P053.InverseFrameDiagram
universe u v w r
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Z : Type r} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem pull_readback (q : ℕ) (CR : V ≃L[ℝ] Z) (CN : W ≃L[ℝ] Z)
    (H : V ≃L[ℝ] W) (TR TN : E ≃L[ℝ] E) (D : E →L[ℝ] E)
    (hcolour : ∀ w, CR.symm (CN w) = H.symm w)
    (htangent : ∀ v, TN (D v) = TR v)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) Z) :
    H.symm.toContinuousLinearMap.compContinuousMultilinearMap
      ((SignedTensorDescent.localValue q CN TN f).compContinuousLinearMap (fun _ => D)) =
      SignedTensorDescent.localValue q CR TR f := by
  have hc (z : Z) : H.symm (CN.symm z) = CR.symm z :=
    (hcolour (CN.symm z)).symm.trans
      (congrArg CR.symm (CN.apply_symm_apply z))
  apply ContinuousMultilinearMap.ext
  intro v
  change H.symm (CN.symm (f (fun j => TN (D (v j))))) =
    CR.symm (f (fun j => TR (v j)))
  rw [hc]
  exact congrArg (fun w => CR.symm (f w)) (funext (fun j => htangent (v j)))

#print axioms pull_readback
end P053.InverseFrameDiagram
