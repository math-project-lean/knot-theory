import Mathlib.Algebra.Module.Equiv.Defs

/-! Evaluation of a linear-map composition after a fixed linear equivalence. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LinearEquivCompApply
universe uK uA uB uC
variable {𝕜 : Type uK} [Semiring 𝕜]
  {A : Type uA} [AddCommMonoid A] [Module 𝕜 A]
  {B : Type uB} [AddCommMonoid B] [Module 𝕜 B]
  {C : Type uC} [AddCommMonoid C] [Module 𝕜 C]

theorem comp_apply (e : B ≃ₗ[𝕜] C) (f : A →ₗ[𝕜] B) (a : A) :
    (e.toLinearMap.comp f) a=e (f a) := by
  exact (LinearMap.comp_apply e.toLinearMap f a).trans
    (congrFun (LinearEquiv.coe_toLinearMap e) (f a))

#print axioms comp_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LinearEquivCompApply
