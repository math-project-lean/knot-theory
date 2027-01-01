import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07

/-! Source-only first ordinal seam for the original TE04 proof.
No relative quotient, cone homotopy or full TE04Data claimed here. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct

open TE03.PureAW
open AD07.UniversalSingular

/-- Prepend the actual zero vertex of the same ordinal, with no contiguity
or injectivity premise on the original coordinate map. -/
def prependLeastFn {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Fin (m + 2) → Fin (n + 1) :=
  Fin.cases 0 f.toOrderHom

theorem prependLeastFn_mono {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Monotone (prependLeastFn f) := by
  intro a b
  refine Fin.cases (motive := fun i => i ≤ b → prependLeastFn f i ≤ prependLeastFn f b)
    ?_ ?_ a
  · intro _
    change (0 : Fin (n + 1)) ≤ _
    exact Fin.zero_le _
  · intro i
    refine Fin.cases
      (motive := fun j => i.succ ≤ j → prependLeastFn f i.succ ≤ prependLeastFn f j)
      ?_ ?_ b
    · intro h
      change i.val + 1 ≤ 0 at h
      omega
    · intro j h
      change f.toOrderHom i ≤ f.toOrderHom j
      apply f.toOrderHom.monotone
      change i.val ≤ j.val
      change i.val + 1 ≤ j.val + 1 at h
      omega

def prependLeast {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨prependLeastFn f, prependLeastFn_mono f⟩

@[simp] theorem prependLeast_at_zero {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (prependLeast f).toOrderHom 0 = 0 := rfl

@[simp] theorem prependLeast_at_succ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (prependLeast f).toOrderHom i.succ = f.toOrderHom i := rfl

private theorem succAbove_zero_first {m : ℕ} (j : Fin (m + 1)) :
    (0 : Fin (m + 2)).succAbove j = j.succ := by
  apply Fin.ext
  rw [skip_value]
  simp

private theorem succAbove_succ_zero_first {m : ℕ} (i : Fin (m + 2)) :
    i.succ.succAbove 0 = 0 := by
  apply Fin.ext
  rw [skip_value]
  have hi : 0 < i.succ.val := by simp
  simp [hi]

private theorem succAbove_succ_shift {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) :
    i.succ.succAbove j.succ = (i.succAbove j).succ := by
  apply Fin.ext
  rw [skip_value]
  change (if j.val + 1 < i.val + 1 then j.val + 1 else j.val + 1 + 1) =
    (i.succAbove j).val + 1
  rw [skip_value]
  split_ifs <;> omega

/-- The first actual geometric face of the cone is the original ordinal map. -/
theorem prependLeast_face_zero {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.δ (0 : Fin (m + 2)) ≫ prependLeast f = f := by
  apply SimplexCategory.Hom.ext
  ext j
  change ((prependLeast f).toOrderHom ((0 : Fin (m + 2)).succAbove j)).val =
    (f.toOrderHom j).val
  rw [succAbove_zero_first] <;> rfl

/-- Every remaining original face is the cone on the preceding original face. -/
theorem prependLeast_face_succ {m n : ℕ} (f : ⦋m + 1⦌ ⟶ ⦋n⦌) (i : Fin (m + 2)) :
    SimplexCategory.δ i.succ ≫ prependLeast f =
      prependLeast (SimplexCategory.δ i ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext j
  change ((prependLeast f).toOrderHom (i.succ.succAbove j)).val =
    ((prependLeast (SimplexCategory.δ i ≫ f)).toOrderHom j).val
  refine Fin.cases ?_ ?_ j
  · rw [succAbove_succ_zero_first] <;> rfl
  · intro k
    rw [succAbove_succ_shift] <;> rfl

abbrev OrdinalPair (n m : ℕ) := (⦋m⦌ ⟶ ⦋n⦌) × (⦋m⦌ ⟶ ⦋n⦌)

def universalTop (n : ℕ) : TopCat.{0} := actualProduct (standardTop n) (standardTop n)

def realizePair {n m : ℕ} (a : OrdinalPair n m) : originalSimplex (universalTop n) m :=
  pairOriginalSimplex (standardTop n) (standardTop n)
    (selectedSimplex (standardTop n) (identitySimplex n) a.1)
    (selectedSimplex (standardTop n) (identitySimplex n) a.2)

def prependPair {n m : ℕ} (a : OrdinalPair n m) : OrdinalPair n (m + 1) :=
  (prependLeast a.1, prependLeast a.2)

/-- Exact ordinal deletion readback using the original singular product
coordinates, not an abstract normalization computation. -/
theorem realizePair_select {n r m : ℕ} (a : OrdinalPair n m) (f : ⦋r⦌ ⟶ ⦋m⦌) :
    selectedSimplex (universalTop n) (realizePair a) f =
      realizePair (f ≫ a.1, f ≫ a.2) := by
  unfold realizePair universalTop
  simp only [pairOriginalSimplex_select, selectedSimplex_comp]

theorem realizePrependPair_headFace {n m : ℕ} (a : OrdinalPair n m) :
    selectedSimplex (universalTop n) (realizePair (prependPair a))
      (SimplexCategory.δ (0 : Fin (m + 2))) = realizePair a := by
  simp only [realizePair_select, prependPair, prependLeast_face_zero] <;> rfl

theorem realizePrependPair_tailFace {n m : ℕ} (a : OrdinalPair n (m + 1))
    (i : Fin (m + 2)) :
    selectedSimplex (universalTop n) (realizePair (prependPair a))
      (SimplexCategory.δ i.succ) =
      realizePair (prependPair (SimplexCategory.δ i ≫ a.1, SimplexCategory.δ i ≫ a.2)) := by
  simp only [realizePair_select, prependPair, prependLeast_face_succ] <;> rfl

#print axioms prependLeast_face_zero
#print axioms prependLeast_face_succ
#print axioms realizePrependPair_headFace
#print axioms realizePrependPair_tailFace

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
