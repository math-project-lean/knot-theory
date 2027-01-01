import P026TensorTransport

/-! Genuine continuous linear pullback equivalence on alternating tensors.
The same actual tangent map acts in every covariant slot; the fibre map
acts once in the value. Both inverse identities are proved pointwise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG42Retained
universe u v w x
variable {E : Type u} {V : Type v} {W : Type w} {F : Type x}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def alternatingPullback (k : ℕ) (T : E ≃L[ℝ] V) (J : W ≃L[ℝ] F) :
    (V [⋀^Fin k]→L[ℝ] W) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E W F (Fin k)
    J.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM T.toContinuousLinearMap)

theorem alternatingPullback_apply (k : ℕ) (T : E ≃L[ℝ] V) (J : W ≃L[ℝ] F)
    (A : V [⋀^Fin k]→L[ℝ] W) (v : Fin k → E) :
    alternatingPullback k T J A v = J (A (fun j => T (v j))) := rfl

theorem alternatingPullback_left_inv (k : ℕ) (T : E ≃L[ℝ] V) (J : W ≃L[ℝ] F)
    (A : V [⋀^Fin k]→L[ℝ] W) :
    alternatingPullback k T.symm J.symm (alternatingPullback k T J A) = A := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [alternatingPullback_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

def alternatingPullbackEquiv (k : ℕ) (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F) :
    (V [⋀^Fin k]→L[ℝ] W) ≃L[ℝ] (E [⋀^Fin k]→L[ℝ] F) where
  toLinearEquiv :=
    { (alternatingPullback k T J.toContinuousLinearEquiv).toLinearMap with
      invFun := alternatingPullback k T.symm J.symm.toContinuousLinearEquiv
      left_inv := alternatingPullback_left_inv k T J.toContinuousLinearEquiv
      right_inv := by
        intro A
        exact alternatingPullback_left_inv k T.symm J.symm.toContinuousLinearEquiv A }
  continuous_toFun := (alternatingPullback k T J.toContinuousLinearEquiv).continuous
  continuous_invFun := (alternatingPullback k T.symm J.symm.toContinuousLinearEquiv).continuous

theorem alternatingPullbackEquiv_apply (k : ℕ) (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (A : V [⋀^Fin k]→L[ℝ] W) (v : Fin k → E) :
    alternatingPullbackEquiv k T J A v = J (A (fun j => T (v j))) := rfl

theorem alternatingPullbackEquiv_symm_apply (k : ℕ) (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (A : E [⋀^Fin k]→L[ℝ] F) (v : Fin k → V) :
    (alternatingPullbackEquiv k T J).symm A v = J.symm (A (fun j => T.symm (v j))) := rfl

#print axioms alternatingPullbackEquiv
#check ContinuousLinearEquiv.ofBijective
#check ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG42Retained
