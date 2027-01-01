import KnotHolonomy.ContractRevision20261027.NativeActualNormalEulerThomStage05Bundle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle

namespace KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation
theorem fourForm_ratio_pos_of_positive {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (A B : V [⋀^Fin 4]→L[ℝ] ℝ)
    (h : ∀ v : Fin 4 → V, 0 < B v → 0 < A v)
    (b : Fin 4 → V) (hb : B b ≠ 0) : 0 < A b / B b := by
  classical
  let v := Function.update b 0 ((B b)⁻¹ • b 0)
  have hv : 0 < B v := by
    dsimp only [v]
    rw [ContinuousAlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul,
      inv_mul_cancel₀ hb]
    exact zero_lt_one
  have ha := h v hv
  dsimp only [v] at ha
  rw [ContinuousAlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul] at ha
  simpa only [div_eq_mul_inv,mul_comm] using ha
end KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation
end
