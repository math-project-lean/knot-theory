import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexScalarWedgeLeibniz
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)

def complexScalarWedgeLinear (k : ℕ) : (A 0) →ₗ[ℂ] (A k) →ₗ[ℂ] (A k) :=
  LinearMap.mk₂ ℂ (complexWedge₀ k)
    (by
      intro a b c
      ext v
      change ((a+b) Fin.elim0) * c v = a Fin.elim0 * c v + b Fin.elim0 * c v
      rw [ContinuousAlternatingMap.add_apply,add_mul])
    (by intro z a b; simp [complexWedge₀,nativeZeroScalar,ContinuousAlternatingMap.smul_apply,mul_smul])
    (by intro a b c; exact smul_add _ _ _)
    (by intro z a b; exact smul_comm _ _ _)

def complexOneWedgeLinear (k : ℕ) : (A 1) →ₗ[ℂ] (A k) →ₗ[ℂ] (A (k+1)) :=
  LinearMap.mk₂ ℂ (complexWedge₁ k)
    (by intro a b c; ext v; simp only [complexWedge₁_apply, ContinuousAlternatingMap.add_apply,
      add_mul,smul_add,Finset.sum_add_distrib])
    (by
      intro z a b
      ext v
      simp only [complexWedge₁_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,zsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)
    (by intro a b c; ext v; simp only [complexWedge₁_apply, ContinuousAlternatingMap.add_apply,
      mul_add,smul_add,Finset.sum_add_distrib])
    (by
      intro z a b
      ext v
      simp only [complexWedge₁_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,zsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)

def complexMiddleWedgeLinear : (A 2) →ₗ[ℂ] (A 2) →ₗ[ℂ] (A 4) :=
  LinearMap.mk₂ ℂ complexWedge₂₂
    (by intro a b c; ext v; simp only [complexWedge₂₂_apply,ContinuousAlternatingMap.add_apply]; ring)
    (by intro z a b; ext v; simp only [complexWedge₂₂_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]; ring)
    (by intro a b c; ext v; simp only [complexWedge₂₂_apply,ContinuousAlternatingMap.add_apply]; ring)
    (by intro z a b; ext v; simp only [complexWedge₂₂_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]; ring)

theorem complexScalarWedgeLinear_apply (k : ℕ) (a : A 0) (b : A k) :
    complexScalarWedgeLinear k a b = complexWedge₀ k a b := rfl
theorem complexOneWedgeLinear_apply (k : ℕ) (a : A 1) (b : A k) :
    complexOneWedgeLinear k a b = complexWedge₁ k a b := rfl
theorem complexMiddleWedgeLinear_apply (a b : A 2) :
    complexMiddleWedgeLinear a b = complexWedge₂₂ a b := rfl

#print axioms complexScalarWedgeLinear_apply
#print axioms complexOneWedgeLinear_apply
#print axioms complexMiddleWedgeLinear_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
