import MP02ActualLastWrap
import MP01ReelaboratedOriginalExpansions
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace WeightedShift
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem finite_shift (q : ℕ) (T : V →ₗ[ℂ] V) (b : Fin (q+1) → V) (c : ℕ → ℂ)
    (eta : ℂ)
    (step : ∀ j : Fin q,T (b j.castSucc)=b j.succ)
    (last : T (b (Fin.last q))= -∑ j,b j)
    (firstc : -c (q+1)=eta*c 1)
    (nextc : ∀ j : Fin q,c (j.val+1)-c (q+1)=eta*c (j.val+2)) :
    T (∑ j : Fin (q+1),c (j.val+1) • b j) =
      eta • ∑ j : Fin (q+1),c (j.val+1) • b j := by
  rw [map_sum]
  simp_rw [map_smul]
  rw [Fin.sum_univ_castSucc]
  simp only [step,last,Fin.val_castSucc,Fin.val_last,smul_neg,Finset.smul_sum]
  rw [Fin.sum_univ_succ (f:=fun j : Fin (q+1) => c (q+1) • b j)]
  rw [Fin.sum_univ_succ (f:=fun j : Fin (q+1) => eta • c (j.val+1) • b j)]
  simp only [Fin.val_zero,zero_add,Fin.val_succ,smul_smul]
  have eq : (∑ j : Fin q,c (j.val+1) • b j.succ) -
      (∑ j : Fin q,c (q+1) • b j.succ) =
      ∑ j : Fin q,(eta*c (j.val+2)) • b j.succ := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←sub_smul,nextc]
  rw [neg_add,←neg_smul,firstc]
  calc
    _ = (eta*c 1) • b 0 + ((∑ j : Fin q,c (j.val+1) • b j.succ) -
      (∑ j : Fin q,c (q+1) • b j.succ)) := by abel
    _ = _ := by rw [eq]
end WeightedShift
