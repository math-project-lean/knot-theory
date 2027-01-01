import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD01
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01

theorem skip_value {m : ℕ} (i : Fin (m+1)) (j : Fin m) :
 (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
 split_ifs with h
 · rw [Fin.succAbove_of_castSucc_lt i j (by exact h)]; rfl
 · rw [Fin.succAbove_of_le_castSucc i j (by exact Nat.le_of_not_gt h)]; rfl

def raisedFront (p q : ℕ) : ⦋p+1⦌ ⟶ ⦋p+q+1⦌ := SimplexCategory.mkHom
 ⟨fun j => ⟨j.val,by omega⟩,fun _ _ h => h⟩
def raisedBack (p q : ℕ) : ⦋q⦌ ⟶ ⦋p+q+1⦌ := SimplexCategory.mkHom
 ⟨fun j => ⟨p+1+j.val,by omega⟩,fun _ _ h => Nat.add_le_add_left h (p+1)⟩

theorem low_front (p q : ℕ) (i : Fin (p+1)) :
 awFront p q ≫ SimplexCategory.δ (⟨i.val,by omega⟩ : Fin (p+q+2)) =
 SimplexCategory.δ i.castSucc ≫ raisedFront p q := by
 apply SimplexCategory.Hom.ext
 ext j
 have hj : j.val < p+1 := j.isLt
 change ((⟨i.val,by omega⟩ : Fin (p+q+2)).succAbove ⟨j.val,by omega⟩).val =
   (i.castSucc.succAbove j).val
 rw [skip_value,skip_value]
 rfl

theorem low_back (p q : ℕ) (i : Fin (p+1)) :
 awBack p q ≫ SimplexCategory.δ (⟨i.val,by omega⟩ : Fin (p+q+2)) = raisedBack p q := by
 apply SimplexCategory.Hom.ext
 ext j
 have hj : j.val < q+1 := j.isLt
 change ((⟨i.val,by omega⟩ : Fin (p+q+2)).succAbove ⟨p+j.val,by omega⟩).val = p+1+j.val
 rw [skip_value]
 simp only [show ¬ (p + j.val < i.val) by omega,ite_false]
 omega
#print axioms low_front
#print axioms low_back
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
