import AD05_T_1059.ActualTotalDifferentialV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
theorem signed_square_point {A B C D E F : Type*}
 [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
 [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
 (h : B →ₗ[ℚ] A) (v : C →ₗ[ℚ] A) (h₁ : D →ₗ[ℚ] B)
 (v₁ : E →ₗ[ℚ] B) (h₂ : E →ₗ[ℚ] C) (v₂ : F →ₗ[ℚ] C)
 (d : D) (e : E) (f : F) (z : ℤ)
 (hh : h (h₁ d) = 0) (vv : v (v₂ f) = 0) (hv : h (v₁ e) = v (h₂ e)) :
 h (h₁ d + (-z) • v₁ e) + z • v (h₂ e + z • v₂ f) = 0 := by
 rw [h.map_add,v.map_add,map_zsmul,map_zsmul,hh,vv,hv]
 simp
#print axioms signed_square_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
