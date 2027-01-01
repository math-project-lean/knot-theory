import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11BaseOperators
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11ExteriorIdentity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open ContinuousAlternatingMap
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}
theorem pull_alt (A : X →L[ℝ] Y) (P : Y →L[ℝ] BaseForm Y k) :
    alternatizeUncurryFin ((compContinuousLinearMapCLM A).comp (P.comp A)) =
    (alternatizeUncurryFin P).compContinuousLinearMap A := by
  apply ContinuousAlternatingMap.ext; intro v
  simp [alternatizeUncurryFin_apply,ContinuousLinearMap.comp_apply,Function.comp_def,Fin.removeNth]
  rfl
theorem linear_pullback_D (A : X →L[ℝ] Y) (f : Y → BaseForm Y k) (hf : ContDiff ℝ ∞ f) (x : X) :
    extDeriv (fun p => (f (A p)).compContinuousLinearMap A) x =
    (extDeriv f (A x)).compContinuousLinearMap A := by
  let L : BaseForm Y k →L[ℝ] BaseForm X k := compContinuousLinearMapCLM A
  have hd := L.hasFDerivAt.comp x ((hf.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt)
  change alternatizeUncurryFin (fderiv ℝ ((⇑L) ∘ f ∘ ⇑A) x) = _
  rw [hd.fderiv]
  exact pull_alt A _
#print axioms linear_pullback_D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
