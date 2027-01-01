import PD021012FacesV4
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01

theorem high_front (p q : ℕ) (i : Fin (q+1)) :
 awFront p q ≫ SimplexCategory.δ (⟨p+1+i.val,by omega⟩ : Fin (p+q+2)) = awFront p (q+1) := by
 apply SimplexCategory.Hom.ext
 ext j
 have hj : j.val < p+1 := j.isLt
 change ((⟨p+1+i.val,by omega⟩ : Fin (p+q+2)).succAbove ⟨j.val,by omega⟩).val = j.val
 rw [skip_value]
 simp only [show j.val < p + 1 + i.val by omega,ite_true]

theorem high_back (p q : ℕ) (i : Fin (q+1)) :
 awBack p q ≫ SimplexCategory.δ (⟨p+1+i.val,by omega⟩ : Fin (p+q+2)) =
 SimplexCategory.δ i.succ ≫ awBack p (q+1) := by
 apply SimplexCategory.Hom.ext
 ext j
 have hj : j.val < q+1 := j.isLt
 change ((⟨p+1+i.val,by omega⟩ : Fin (p+q+2)).succAbove ⟨p+j.val,by omega⟩).val =
 p+(i.succ.succAbove j).val
 rw [skip_value,skip_value]
 simp only [Fin.val_succ]
 split_ifs <;> omega

theorem junction_front (p q : ℕ) :
 SimplexCategory.δ (Fin.last (p+1)) ≫ raisedFront p q = awFront p (q+1) := by
 apply SimplexCategory.Hom.ext
 ext j
 have hj : j.val < p+1 := j.isLt
 change ((Fin.last (p+1)).succAbove j).val = j.val
 rw [skip_value]
 simp only [Fin.val_last,show j.val < p + 1 by omega,ite_true]

theorem junction_back (p q : ℕ) :
 raisedBack p q = SimplexCategory.δ (0 : Fin (q+2)) ≫ awBack p (q+1) := by
 apply SimplexCategory.Hom.ext
 ext j
 have hj : j.val < q+1 := j.isLt
 change p+1+j.val = p+((0 : Fin (q+2)).succAbove j).val
 rw [skip_value]
 simp only [Fin.val_zero,Nat.not_lt_zero,ite_false]
 omega
#print axioms high_front
#print axioms high_back
#print axioms junction_front
#print axioms junction_back
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
