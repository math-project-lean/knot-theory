import Mathlib.Algebra.Module.Equiv.Defs

/-! Inverse read of a linear map transported by an existing linear equivalence. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LinearEquivCompRead
universe uK uA uB uC uV
variable {𝕜 : Type uK} [Semiring 𝕜]
  {A : Type uA} [AddCommMonoid A] [Module 𝕜 A]
  {B : Type uB} [AddCommMonoid B] [Module 𝕜 B]
  {C : Type uC} [AddCommMonoid C] [Module 𝕜 C]
  {V : Type uV}

theorem read_comp (e : B ≃ₗ[𝕜] C) (f : A →ₗ[𝕜] B) (f0 : A → B)
    (hf : ∀a,f a=f0 a) (read : B → V) (value : A → V)
    (hread : ∀a,read (f0 a)=value a) (a : A) :
    read (e.symm ((e.toLinearMap.comp f) a))=value a := by
  have hc := congrArg e.symm (LinearMap.comp_apply e.toLinearMap f a)
  exact (congrArg read (hc.trans ((e.symm_apply_apply (f a)).trans (hf a)))).trans (hread a)

#print axioms read_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LinearEquivCompRead
