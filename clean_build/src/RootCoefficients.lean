import FiniteWeightedShift
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace WeightedShift
theorem root_coefficient_first (p : ℕ) (eta : ℂ) (root : eta^(p+1)=1) :
    -(eta⁻¹^p-1)=eta*(eta⁻¹-1) := by
  have ne : eta≠0 := by intro h; simp [h] at root
  have last : eta⁻¹^p=eta := by
    apply (mul_right_cancel₀ (pow_ne_zero p ne))
    rw [←mul_pow,inv_mul_cancel₀ ne,one_pow,←pow_succ',root]
  rw [last]
  field_simp
  ring

theorem root_coefficient_next (p j : ℕ) (eta : ℂ) (root : eta^(p+1)=1) :
    (eta⁻¹ ^ (j+1)-1)-(eta⁻¹^p-1)=eta*(eta⁻¹ ^ (j+2)-1) := by
  have ne : eta≠0 := by intro h; simp [h] at root
  have last : eta⁻¹^p=eta := by
    apply (mul_right_cancel₀ (pow_ne_zero p ne))
    rw [←mul_pow,inv_mul_cancel₀ ne,one_pow,←pow_succ',root]
  have recurrence : eta*(eta⁻¹ ^ (j+2))=eta⁻¹ ^ (j+1) := by
    rw [show j+2=(j+1)+1 by omega,pow_succ,←mul_assoc]
    calc
      eta * eta⁻¹ ^ (j + 1) * eta⁻¹ = (eta*eta⁻¹)*eta⁻¹ ^ (j+1) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ne,one_mul]
  rw [last,mul_sub,recurrence]
  ring
#print axioms root_coefficient_first
#print axioms root_coefficient_next
end WeightedShift
