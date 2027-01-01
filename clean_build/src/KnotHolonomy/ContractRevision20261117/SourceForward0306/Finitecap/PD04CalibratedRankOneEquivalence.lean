import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralSupportRank
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
def calibratedRankOne (rank : M ≃ₗ[R] R) (F : M →ₗ[R] R) (c : M) (hc : F c = 1) : M ≃ₗ[R] R := by
  let b := rank.symm 1
  have rb (x : M) : x = rank x • b := by apply rank.injective;simp [b]
  have coeff (x : M) : F x = rank x * F b := (congrArg F (rb x)).trans (F.map_smul _ _)
  have inv : rank c * F b = 1 := (coeff c).symm.trans hc
  exact { F with
    invFun := fun r => r • c
    left_inv := fun x => by
      apply rank.injective
      rw [map_smul];change F x * rank c = rank x; rw [coeff]
      rw [mul_assoc,mul_comm (F b),inv,mul_one]
    right_inv := fun r => by simp [hc] }
theorem calibratedRankOne_preserves (rank : M ≃ₗ[R] R) (F : M →ₗ[R] R) (c : M) (hc : F c = 1) : calibratedRankOne rank F c hc c = 1 := hc
#print axioms calibratedRankOne
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
