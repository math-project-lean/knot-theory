import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04BilinearBoundaryDescent
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
variable {E F G : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

def sesquiPrecomposeRight (P : E →ₛₗ[starRingEnd ℂ] (F →ₗ[ℂ] ℂ))
    (j : G →ₗ[ℂ] F) : E →ₛₗ[starRingEnd ℂ] (G →ₗ[ℂ] ℂ) where
  toFun e := (P e).comp j
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change P (a+b) (j c) = P a (j c) + P b (j c)
    rw [map_add,LinearMap.add_apply]
  map_smul' z a := by
    apply LinearMap.ext
    intro c
    change P (z • a) (j c) = star z * P a (j c)
    exact congrArg (fun L : F →ₗ[ℂ] ℂ => L (j c)) (map_smulₛₗ P z a)

theorem sesquiPrecomposeRight_apply (P : E →ₛₗ[starRingEnd ℂ] (F →ₗ[ℂ] ℂ))
    (j : G →ₗ[ℂ] F) (e : E) (g : G) :
    sesquiPrecomposeRight P j e g = P e (j g) := rfl

#print axioms sesquiPrecomposeRight_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
