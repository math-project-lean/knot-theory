import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Chebyshev powers of two by two determinant-one matrices. -/

namespace KnotHolonomy

noncomputable section

variable {R : Type*} [CommRing R]

noncomputable def matrixChebS (n : ℤ) (t : R) : R :=
  (Polynomial.Chebyshev.S R n).eval t

@[simp] theorem matrixChebS_zero (t : R) : matrixChebS 0 t = 1 := by
  simp [matrixChebS]

@[simp] theorem matrixChebS_neg_one (t : R) : matrixChebS (-1) t = 0 := by
  simp [matrixChebS]

theorem matrixChebS_add_one (n : ℤ) (t : R) :
    matrixChebS (n + 1) t = t * matrixChebS n t - matrixChebS (n - 1) t := by
  simp [matrixChebS, Polynomial.Chebyshev.S_add_one]

/-- The two-dimensional Cayley--Hamilton identity, proved entrywise. -/
theorem matrix_two_sq (A : Matrix (Fin 2) (Fin 2) R) (hd : A.det = 1) :
    A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.smul_apply, smul_eq_mul]
  all_goals first | (solve | ring) | linear_combination -hd

/-- The matrix power is derived from its trace and determinant, not specified
by the desired scalar Riley formula. -/
theorem matrix_pow_succ_chebyshev (A : Matrix (Fin 2) (Fin 2) R)
    (hd : A.det = 1) (n : ℕ) :
    A ^ (n + 1) = matrixChebS (n : ℤ) A.trace • A -
      matrixChebS ((n : ℤ) - 1) A.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := matrixChebS_add_one (n : ℤ) A.trace
    have hstep : A ^ (n + 1 + 1) =
        matrixChebS ((n : ℤ) + 1) A.trace • A -
          matrixChebS (n : ℤ) A.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
      calc
        A ^ (n + 1 + 1) = A ^ (n + 1) * A := by rw [pow_succ]
        _ = (matrixChebS (n : ℤ) A.trace • A -
            matrixChebS ((n : ℤ) - 1) A.trace • 1) * A := by rw [ih]
        _ = matrixChebS (n : ℤ) A.trace • (A ^ 2) -
            matrixChebS ((n : ℤ) - 1) A.trace • A := by
          rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, pow_two]
        _ = matrixChebS ((n : ℤ) + 1) A.trace • A -
            matrixChebS (n : ℤ) A.trace • 1 := by
          rw [matrix_two_sq A hd, hs]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right] using hstep

end
end KnotHolonomy