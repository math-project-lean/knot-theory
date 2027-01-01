import SC25OriginalCubeNormalization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def positiveScalarEquiv (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E where
  toFun := fun y => r • y
  invFun := fun y => r⁻¹ • y
  left_inv := by intro y; dsimp only; rw [smul_smul,inv_mul_cancel₀ hr,one_smul]
  right_inv := by intro y; dsimp only; rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  map_add' := smul_add r
  map_smul' := by intro s y; exact smul_comm r s y
  continuous_toFun := continuous_const_smul r
  continuous_invFun := continuous_const_smul r⁻¹

theorem positiveScalarEquiv_local_id {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : Module.finrank ℝ E = k) :
    integralRelativeHomologyMap k
      (positiveScalarEquiv (E:=E) r hr.ne' : C(E,E))
      (PD05.linearPreservesPuncture (positiveScalarEquiv (E:=E) r hr.ne')) = LinearMap.id := by
  apply PD05.positive_linear_local_degree _ _ k hk
  change 0 < LinearMap.det (r • (LinearMap.id : E →ₗ[ℝ] E))
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos hr _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
