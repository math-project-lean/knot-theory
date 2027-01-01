import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology

/-- Ordinal maps giving the affine restrictions of the original simplex. -/
def awFront (p q : ℕ) : ⦋p⦌ ⟶ ⦋p+q⦌ := SimplexCategory.mkHom
 ⟨fun j => ⟨j.val,by omega⟩,fun _ _ h => h⟩

def awBack (p q : ℕ) : ⦋q⦌ ⟶ ⦋p+q⦌ := SimplexCategory.mkHom
 ⟨fun j => ⟨p+j.val,by omega⟩,fun _ _ h => Nat.add_le_add_left h p⟩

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
/-- The totalized second factor sign is the original omitted-vertex sign. -/
theorem back_face_sign (p j : ℕ) :
    (-1 : ℚ)^p * (-1 : ℚ)^j = (-1 : ℚ)^(p+j) :=
  (pow_add (-1 : ℚ) p j).symm

/-- The first face of the right list cancels the last face of the left list,
after the two literal junction identities identify their affine maps. -/
theorem junction_sign (p : ℕ) :
    (-1 : ℚ)^(p+1) + (-1 : ℚ)^p = 0 := by
  rw [pow_succ, mul_neg_one, neg_add_cancel]

#print axioms low_front
#print axioms low_back
#print axioms high_front
#print axioms high_back
#print axioms junction_front
#print axioms junction_back
#print axioms back_face_sign
#print axioms junction_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
