import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
Algebra of the SOURCE/OLD-target matrix dictionary.  No geometric linking
identification is defined by these formulae.  A geometric consumer must prove
that the actual positive SOURCE pairing is the transpose of the raw degree
matrix, and that the actual positive OLD-target pairing is its negative.
-/
noncomputable section
open scoped Matrix
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261024.SeifertMatrixAlgebra

variable {n : Type} [Fintype n] [DecidableEq n]

def ltMatrix (A : Matrix n n ℝ) (z : ℂ) : Matrix n n ℂ :=
  fun i j => (1 - z) * (A i j : ℂ) + (1 - star z) * (A j i : ℂ)

theorem ltMatrix_isHermitian (A : Matrix n n ℝ) (z : ℂ) :
    (ltMatrix A z).IsHermitian := by
  change (ltMatrix A z).conjTranspose = ltMatrix A z
  ext i j
  simp [Matrix.conjTranspose_apply, ltMatrix, add_comm]

/-- Same z, not inverse z: transposing a real Seifert matrix transposes H. -/
theorem ltMatrix_transpose (A : Matrix n n ℝ) (z : ℂ) :
    ltMatrix A.transpose z = (ltMatrix A z).transpose := by
  ext i j
  rfl

/-- The same operation is entrywise complex conjugation, preserving inertia. -/
theorem ltMatrix_transpose_eq_conj (A : Matrix n n ℝ) (z : ℂ) :
    ltMatrix A.transpose z = (ltMatrix A z).map star := by
  ext i j
  simp [ltMatrix, Matrix.transpose_apply, Matrix.map_apply, add_comm]

theorem ltMatrix_neg (A : Matrix n n ℝ) (z : ℂ) :
    ltMatrix (-A) z = -(ltMatrix A z) := by
  ext i j
  simp [ltMatrix, mul_neg, add_comm]

/-- Equality of the full characteristic polynomials, not a numerical sample. -/
theorem ltMatrix_transpose_charpoly (A : Matrix n n ℝ) (z : ℂ) :
    (ltMatrix A.transpose z).charpoly = (ltMatrix A z).charpoly := by
  rw [ltMatrix_transpose, Matrix.charpoly_transpose]

/-- Hermitian inertia, in the same positive-minus-negative convention as task03.06. -/
def signature {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℤ :=
  ((Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card : ℤ) -
    ((Finset.univ.filter (fun i => hA.eigenvalues i < 0)).card : ℤ)

/-- Maximal negative inertia is equivalent to strict negativity of every eigenvalue. -/
theorem signature_eq_neg_card_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    signature hA = -(Fintype.card n : ℤ) ↔ ∀ i, hA.eigenvalues i < 0 := by
  classical
  constructor
  · intro h
    have hcard := Finset.card_filter_le (Finset.univ : Finset n)
      (fun i => hA.eigenvalues i < 0)
    have hne : (Finset.univ.filter (fun i => hA.eigenvalues i < 0)).card =
        Fintype.card n := by
      unfold signature at h
      simp only [Finset.card_univ] at hcard
      omega
    have heq : Finset.univ.filter (fun i => hA.eigenvalues i < 0) =
        (Finset.univ : Finset n) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by simp only [Finset.card_univ, hne, le_refl])
    intro i
    have hi : i ∈ Finset.univ.filter (fun i => hA.eigenvalues i < 0) := by
      rw [heq]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · intro h
    have hneg : Finset.univ.filter (fun i => hA.eigenvalues i < 0) =
        (Finset.univ : Finset n) := Finset.filter_eq_self.mpr (fun i _ => h i)
    have hpos : Finset.univ.filter (fun i => 0 < hA.eigenvalues i) = (∅ : Finset n) := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (not_lt_of_ge (h i).le) (Finset.mem_filter.mp hi).2
    simp [signature, hneg, hpos]

/-- Every eigenvalue of a second Hermitian matrix with the same characteristic
polynomial is one of the first one's real eigenvalues. No ordering is assumed. -/
theorem eigenvalue_mem_of_charpoly_eq {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (heq : B.charpoly = A.charpoly) (j : n) :
    ∃ i : n, hB.eigenvalues j = hA.eigenvalues i := by
  have hz : Polynomial.eval (hB.eigenvalues j : ℂ) B.charpoly = 0 := by
    rw [hB.charpoly_eq, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp
  rw [heq, hA.charpoly_eq, Polynomial.eval_prod] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hi
  have hreal := congrArg Complex.re (sub_eq_zero.mp hi)
  exact ⟨i, by simpa using hreal⟩

/-- Transpose preserves the full negative-inertia endpoint used by task03.06. -/
theorem negative_signature_transpose {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : signature hA = -(Fintype.card n : ℤ)) :
    signature hA.transpose = -(Fintype.card n : ℤ) := by
  apply (signature_eq_neg_card_iff hA.transpose).mpr
  have hn := (signature_eq_neg_card_iff hA).mp h
  intro j
  obtain ⟨i, hi⟩ := eigenvalue_mem_of_charpoly_eq hA hA.transpose (Matrix.charpoly_transpose A) j
  rw [hi]
  exact hn i

def alexanderMatrix (A : Matrix n n ℝ) (z : ℂ) : Matrix n n ℂ :=
  fun i j => (A i j : ℂ) - z * (A j i : ℂ)

theorem alexanderMatrix_transpose (A : Matrix n n ℝ) (z : ℂ) :
    alexanderMatrix A.transpose z = (alexanderMatrix A z).transpose := by
  ext i j
  rfl

/-- No normalizing unit is inserted when the actual raw matrix is transposed. -/
theorem alexander_det_transpose (A : Matrix n n ℝ) (z : ℂ) :
    (alexanderMatrix A.transpose z).det = (alexanderMatrix A z).det := by
  rw [alexanderMatrix_transpose, Matrix.det_transpose]

theorem alexanderMatrix_neg (A : Matrix n n ℝ) (z : ℂ) :
    alexanderMatrix (-A) z = -(alexanderMatrix A z) := by
  ext i j
  simp only [alexanderMatrix, Matrix.neg_apply, Complex.ofReal_neg]
  ring

/-- In rank two the OLD-target minus leaves the determinant unchanged. -/
theorem alexander_det_neg_two (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (alexanderMatrix (-A) z).det = (alexanderMatrix A z).det := by
  rw [alexanderMatrix_neg, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.neg_apply]
  ring

end KnotHolonomy.ContractRevision20261024.SeifertMatrixAlgebra
