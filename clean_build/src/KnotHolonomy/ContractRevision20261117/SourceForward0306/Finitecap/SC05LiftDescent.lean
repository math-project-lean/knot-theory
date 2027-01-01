import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01LinearQuotients
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
variable [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
/-- A map of eligible lifts killing the actual kernel determines its linear
map on closed quotient classes before factoring out quotient boundaries. -/
def descendSurj (f : A →ₗ[ℂ] B) (hf : Function.Surjective f) (g : A →ₗ[ℂ] C)
    (hg : LinearMap.ker f ≤ LinearMap.ker g) : B →ₗ[ℂ] C :=
  ((LinearMap.ker f).liftQ g hg).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
theorem descendSurj_apply (f : A →ₗ[ℂ] B) (hf : Function.Surjective f) (g : A →ₗ[ℂ] C)
    (hg : LinearMap.ker f ≤ LinearMap.ker g) (a : A) : descendSurj f hf g hg (f a) = g a := by
  change (LinearMap.ker f).liftQ g hg ((f.quotKerEquivOfSurjective hf).symm (f a)) = g a
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
#print axioms descendSurj_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
