import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04BilinearBoundaryDescent
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def normalizeConjugatePair (z : ℂ) (J : E →ₛₗ[starRingEnd ℂ] E)
    (L : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) : E →ₛₗ[starRingEnd ℂ] (F →ₗ[ℂ] ℂ) where
  toFun a := z • L (J a)
  map_add' a b := by rw [map_add,map_add,smul_add]
  map_smul' c a := by rw [map_smulₛₗ,map_smul,smul_comm]

theorem normalizeConjugatePair_apply (z : ℂ) (J : E →ₛₗ[starRingEnd ℂ] E)
    (L : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (a : E) (b : F) :
    normalizeConjugatePair z J L a b = z * L (J a) b := rfl

#print axioms normalizeConjugatePair_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
