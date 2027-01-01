import PD021012HighFacesV3
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
theorem finite_splice {V : Type*} [AddCommGroup V] (p q : ℕ)
 (I : Fin (p+q+2) → V) (L : Fin (p+2) → V) (R : Fin (q+2) → V)
 (hl : ∀ i : Fin (p+1), I ⟨i.val,by omega⟩ = L i.castSucc)
 (hr : ∀ i : Fin (q+1), I ⟨p+1+i.val,by omega⟩ = R i.succ)
 (hj : L (Fin.last (p+1))=R 0) :
 (∑ i, ((-1:ℤ)^i.val) • I i) =
 (∑ i, ((-1:ℤ)^i.val) • L i) + ((-1:ℤ)^p) • (∑ i, ((-1:ℤ)^i.val) • R i) := by
 have e : p+q+2=(p+1)+(q+1) := by omega
 have hs : (∑ i, ((-1:ℤ)^i.val) • I i) =
   ∑ i : Fin ((p+1)+(q+1)), ((-1:ℤ)^i.val) • I ⟨i.val,by omega⟩ := by
  apply Fintype.sum_equiv (finCongr e)
  intro i
  rfl
 rw [hs,Fin.sum_univ_add]
 simp only [Fin.val_castAdd,Fin.val_natAdd,hl,hr]
 rw [Fin.sum_univ_castSucc (fun i : Fin (p+2) => ((-1:ℤ)^i.val) • L i)]
 rw [Fin.sum_univ_succ (fun i : Fin (q+2) => ((-1:ℤ)^i.val) • R i)]
 simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,pow_zero,one_smul,hj,smul_add]
 have ht : (∑ i : Fin (q+1), ((-1:ℤ)^(p+1+i.val)) • R i.succ) =
   ((-1:ℤ)^p) • ∑ i : Fin (q+1), ((-1:ℤ)^(i.val+1)) • R i.succ := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,←pow_add]
  congr 2
  omega
 rw [ht]
 simp only [pow_succ,mul_neg_one,neg_smul]
 abel
#print axioms finite_splice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
