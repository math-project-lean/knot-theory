import P040ReuseSphere754CoefficientLocal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
/-- Over the ACTUAL rational coefficient field a one-dimensional linear map
of order three is identity; no choice of its scalar/sign is assumed. -/
theorem rational_rank_one_cube_identity {M : Type} [AddCommGroup M] [Module ℚ M]
    (e : ULift ℚ ≃ₗ[ℚ] M) (T : M →ₗ[ℚ] M) (hT : ∀ x, T (T (T x)) = x) :
    ∀ x, T x = x := by
  let v := e (ULift.up 1)
  have span (x : M) : x = (e.symm x).down • v := by
    dsimp [v]
    rw [←e.map_smul]
    apply e.symm.injective
    simp only [LinearEquiv.symm_apply_apply]
    apply ULift.ext
    simp
  let a : ℚ := (e.symm (T v)).down
  have hv : T v = a • v := span (T v)
  have hh := hT v
  rw [hv,map_smul,hv,map_smul,map_smul,hv] at hh
  have he := congrArg (fun x => (e.symm x).down) hh
  have ha : a*a*a = 1 := by
    simpa [v,map_smul,smul_smul,mul_assoc] using he
  have ha1 : a = 1 := by
    have hp : 0 < a*a+a+1 := by nlinarith [sq_nonneg (a+(1/2:ℚ))]
    have hf : (a-1)*(a*a+a+1)=0 := by nlinarith [ha]
    rcases mul_eq_zero.mp hf with h|h
    · linarith
    · linarith
  intro x
  conv_lhs => rw [span x]
  rw [map_smul,hv,ha1,one_smul]
  exact (span x).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
