import P026TensorAllSlots

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026TensorAllSlots
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {r : ℕ}
variable (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)

theorem derivative_add (s t : E → Tensor r E V) (z : E)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    derivative Γ A (s+t) z = derivative Γ A s z + derivative Γ A t z := by
  ext b
  simp only [derivative_apply,Pi.add_apply,fderiv_add hs ht,map_add,add_apply,Finset.sum_add_distrib]
  abel

theorem derivative_const_smul (c : ℝ) (s : E → Tensor r E V) (z : E) :
    derivative Γ A (c • s) z = c • derivative Γ A s z := by
  ext b
  simp only [derivative_apply]
  rw [show fderiv ℝ (c • s) = c • fderiv ℝ s from fderiv_const_smul_field (𝕜 := ℝ) (f := s) c]
  simp only [Pi.smul_apply,derivative_apply,
    map_smul,smul_apply,Finset.smul_sum,smul_sub,smul_add]

theorem derivative_scalar_leibniz (φ : E → ℝ) (s : E → Tensor r E V) (z : E)
    (hφ : DifferentiableAt ℝ φ z) (hs : DifferentiableAt ℝ s z)
    (b : Fin (r+1) → E) :
    derivative Γ A (fun y => φ y • s y) z b =
      fderiv ℝ φ z (b 0) • s z (Fin.tail b) + φ z • derivative Γ A s z b := by
  rw [derivative_apply,derivative_apply,fderiv_fun_smul hφ hs]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,
    map_smul,smul_sub,smul_add,Finset.smul_sum]
  abel

/-- Rank zero has no tangent-slot correction. In particular the original
cap coefficient zero is literally d on original-fibre sections. -/
theorem direction_rank_zero (s : E → Tensor 0 E V) (z w : E) (a : Fin 0 → E) :
    direction Γ A s z w a = fderiv ℝ s z w a + A z w (s z a) := by
  rw [direction_apply]
  simp

theorem direction_rank_zero_cap (s : E → Tensor 0 E V) (z w : E) (a : Fin 0 → E) :
    direction Γ (0 : E → E →L[ℝ] V →L[ℝ] V) s z w a = fderiv ℝ s z w a := by
  rw [direction_rank_zero]
  simp

#print axioms derivative_scalar_leibniz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026TensorAllSlots
end
