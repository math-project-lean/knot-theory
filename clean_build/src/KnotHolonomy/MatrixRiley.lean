import KnotHolonomy.MatrixChebyshev
import KnotHolonomy.RileyAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Complex.Module

/-! An explicit matrix-word bridge to the scalar symmetric Riley expression.
The word is an actual product of matrix powers. No topological knot or
representation classification is asserted by this algebraic calculation. -/

namespace KnotHolonomy
noncomputable section
open Matrix
variable {R : Type*} [CommRing R]

noncomputable def rileyMatrixA (M N : R) : Matrix (Fin 2) (Fin 2) R := !![M, 1; 0, N]
noncomputable def rileyMatrixAInv (M N : R) : Matrix (Fin 2) (Fin 2) R := !![N, -1; 0, M]
noncomputable def rileyMatrixB (M N y : R) : Matrix (Fin 2) (Fin 2) R := !![M, 0; 2-y, N]
noncomputable def rileyMatrixBInv (M N y : R) : Matrix (Fin 2) (Fin 2) R := !![N, 0; y-2, M]

/-- The displayed symmetric double-twist matrix word, defined by actual powers. -/
noncomputable def rileyMatrixWord (m : ℕ) (M N y : R) : Matrix (Fin 2) (Fin 2) R :=
  (rileyMatrixA M N * rileyMatrixBInv M N y)^m *
    (rileyMatrixAInv M N * rileyMatrixB M N y)^m

theorem riley_matrix_inverses (M N y : R) (hMN : M*N=1) :
    rileyMatrixA M N * rileyMatrixAInv M N = 1 ∧
    rileyMatrixAInv M N * rileyMatrixA M N = 1 ∧
    rileyMatrixB M N y * rileyMatrixBInv M N y = 1 ∧
    rileyMatrixBInv M N y * rileyMatrixB M N y = 1 := by
  have hNM : N*M=1 := by simpa [mul_comm] using hMN
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rileyMatrixA, rileyMatrixAInv, rileyMatrixB, rileyMatrixBInv,
      Matrix.mul_apply, Fin.sum_univ_two, hMN, hNM] <;> ring

theorem riley_matrix_factor_left (M N y : R) (hMN : M*N=1) :
    rileyMatrixA M N * rileyMatrixBInv M N y = !![y-1, M; (y-2)*N, 1] := by
  have hNM : N*M=1 := by simpa [mul_comm] using hMN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rileyMatrixA, rileyMatrixBInv, Matrix.mul_apply, Fin.sum_univ_two, hMN, hNM] <;> ring

theorem riley_matrix_factor_right (M N y : R) (hMN : M*N=1) :
    rileyMatrixAInv M N * rileyMatrixB M N y = !![y-1, -N; (2-y)*M, 1] := by
  have hNM : N*M=1 := by simpa [mul_comm] using hMN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rileyMatrixAInv, rileyMatrixB, Matrix.mul_apply, Fin.sum_univ_two, hMN, hNM] <;> ring

theorem riley_matrix_factor_left_det (M N y : R) (hMN : M*N=1) :
    (rileyMatrixA M N * rileyMatrixBInv M N y).det = 1 := by
  rw [riley_matrix_factor_left M N y hMN, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -(y-2)*hMN

theorem riley_matrix_factor_right_det (M N y : R) (hMN : M*N=1) :
    (rileyMatrixAInv M N * rileyMatrixB M N y).det = 1 := by
  rw [riley_matrix_factor_right M N y hMN, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (2-y)*hMN

theorem riley_matrix_factor_left_trace (M N y : R) (hMN : M*N=1) :
    (rileyMatrixA M N * rileyMatrixBInv M N y).trace = y := by
  rw [riley_matrix_factor_left M N y hMN, Matrix.trace_fin_two]
  simp

theorem riley_matrix_factor_right_trace (M N y : R) (hMN : M*N=1) :
    (rileyMatrixAInv M N * rileyMatrixB M N y).trace = y := by
  rw [riley_matrix_factor_right M N y hMN, Matrix.trace_fin_two]
  simp

/-- Cayley--Hamilton evaluated on the first actual factor. -/
theorem riley_matrix_factor_left_pow (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    (rileyMatrixA M N * rileyMatrixBInv M N y)^m =
      !![matrixChebS (m:ℤ) y - matrixChebS ((m:ℤ)-1) y,
         M*matrixChebS ((m:ℤ)-1) y;
         (y-2)*N*matrixChebS ((m:ℤ)-1) y,
         matrixChebS (m:ℤ) y + (1-y)*matrixChebS ((m:ℤ)-1) y] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [matrix_pow_succ_chebyshev _ (riley_matrix_factor_left_det M N y hMN),
    riley_matrix_factor_left_trace M N y hMN, riley_matrix_factor_left M N y hMN]
  have hs := matrixChebS_add_one (n:ℤ) y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, hs] <;> ring

theorem riley_matrix_factor_right_pow (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    (rileyMatrixAInv M N * rileyMatrixB M N y)^m =
      !![matrixChebS (m:ℤ) y - matrixChebS ((m:ℤ)-1) y,
         -N*matrixChebS ((m:ℤ)-1) y;
         (2-y)*M*matrixChebS ((m:ℤ)-1) y,
         matrixChebS (m:ℤ) y + (1-y)*matrixChebS ((m:ℤ)-1) y] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [matrix_pow_succ_chebyshev _ (riley_matrix_factor_right_det M N y hMN),
    riley_matrix_factor_right_trace M N y hMN, riley_matrix_factor_right M N y hMN]
  have hs := matrixChebS_add_one (n:ℤ) y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, hs] <;> ring

/-- The closed matrix is proved equal to the actual word. -/
theorem riley_matrix_word_entries (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    rileyMatrixWord m M N y =
      let s := matrixChebS ((m:ℤ)-1) y
      let a := matrixChebS (m:ℤ) y - s
      let b := matrixChebS (m:ℤ) y + (1-y)*s
      !![a^2+(2-y)*M^2*s^2, s*(M*b-N*a);
         (2-y)*(s*(M*b-N*a)), b^2+(2-y)*N^2*s^2] := by
  rw [rileyMatrixWord, riley_matrix_factor_left_pow m hm M N y hMN,
    riley_matrix_factor_right_pow m hm M N y hMN, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

noncomputable def matrixRileyTau (m : ℤ) (X y : R) : R :=
  2+(y-2)*(y+2-X)*matrixChebS (m-1) y^2
noncomputable def matrixRileyMu (m : ℤ) (X y : R) : R :=
  1+(y+2-X)*matrixChebS (m-1) y*(matrixChebS m y-matrixChebS (m-1) y)
noncomputable def matrixRileyF (m : ℤ) (X y : R) : R :=
  matrixChebS m (matrixRileyTau m X y) -
    matrixRileyMu m X y * matrixChebS (m-1) (matrixRileyTau m X y)

theorem matrixChebS_quadratic_identity (m : ℤ) (y : R) :
    matrixChebS m y^2-y*matrixChebS m y*matrixChebS (m-1) y+
      matrixChebS (m-1) y^2=1 := by
  have h := congrArg (fun p : Polynomial R => p.eval y)
    (Polynomial.Chebyshev.S_sq_add_S_sq R (m-1))
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, sub_add_cancel] at h
  dsimp [matrixChebS]
  linear_combination h



theorem riley_matrix_word_det (m : ℕ) (M N y : R) (hMN : M*N=1) :
    (rileyMatrixWord m M N y).det = 1 := by
  simp only [rileyMatrixWord, Matrix.det_mul, Matrix.det_pow,
    riley_matrix_factor_left_det M N y hMN, riley_matrix_factor_right_det M N y hMN,
    one_pow, one_mul]

theorem riley_matrix_word_trace (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    (rileyMatrixWord m M N y).trace = matrixRileyTau (m:ℤ) ((M+N)^2) y := by
  rw [riley_matrix_word_entries m hm M N y hMN, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  dsimp [matrixRileyTau]
  have hc := matrixChebS_quadratic_identity (m:ℤ) y
  linear_combination 2*hc+2*(y-2)*matrixChebS ((m:ℤ)-1) y^2*hMN

theorem riley_matrix_word_mu (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    (rileyMatrixWord m M N y) 0 0 - (M-N)*(rileyMatrixWord m M N y) 0 1 =
      matrixRileyMu (m:ℤ) ((M+N)^2) y := by
  rw [riley_matrix_word_entries m hm M N y hMN]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  dsimp [matrixRileyMu]
  have hc := matrixChebS_quadratic_identity (m:ℤ) y
  linear_combination hc+(4*matrixChebS (m:ℤ) y*matrixChebS ((m:ℤ)-1) y-
    (y+2)*matrixChebS ((m:ℤ)-1) y^2)*hMN

theorem riley_matrix_word_symmetry (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    (rileyMatrixWord m M N y) 1 0 = (2-y)*(rileyMatrixWord m M N y) 0 1 := by
  rw [riley_matrix_word_entries m hm M N y hMN]
  simp

/-- A general Cayley--Hamilton residual calculation for the displayed meridian matrices. -/
theorem riley_matrix_power_residual (m : ℕ) (hm : 1 ≤ m) (M N y : R)
    (P : Matrix (Fin 2) (Fin 2) R) (hd : P.det=1) (hsym : P 1 0=(2-y)*P 0 1) :
    rileyMatrixA M N * P^m - P^m * rileyMatrixB M N y =
      let f := matrixChebS (m:ℤ) P.trace-
        (P 0 0-(M-N)*P 0 1)*matrixChebS ((m:ℤ)-1) P.trace
      !![0, f; -(2-y)*f, 0] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [matrix_pow_succ_chebyshev P hd]
  simp only [Nat.cast_succ, add_sub_cancel_right]
  rw [matrixChebS_add_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rileyMatrixA, rileyMatrixB, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, hsym] <;> ring

/-- Exact residual of the actual powered word, rather than a scalar-defined matrix. -/
theorem riley_matrix_word_residual (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    rileyMatrixA M N * (rileyMatrixWord m M N y)^m -
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y =
      !![0, matrixRileyF (m:ℤ) ((M+N)^2) y;
        -(2-y)*matrixRileyF (m:ℤ) ((M+N)^2) y, 0] := by
  have h := riley_matrix_power_residual m hm M N y (rileyMatrixWord m M N y)
    (riley_matrix_word_det m M N y hMN) (riley_matrix_word_symmetry m hm M N y hMN)
  rw [riley_matrix_word_trace m hm M N y hMN,
    riley_matrix_word_mu m hm M N y hMN] at h
  exact h

/-- The full matrix relator is equivalent to the scalar Riley equation. -/
theorem riley_matrix_relation_iff (m : ℕ) (hm : 1 ≤ m) (M N y : R) (hMN : M*N=1) :
    rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y ↔
      matrixRileyF (m:ℤ) ((M+N)^2) y = 0 := by
  rw [← sub_eq_zero, riley_matrix_word_residual m hm M N y hMN]
  constructor
  · intro h
    have he := congrArg (fun P : Matrix (Fin 2) (Fin 2) R => P 0 1) h
    simpa using he
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

@[simp] theorem matrixRileyF_real (m : ℤ) (X y : ℝ) :
    matrixRileyF m X y = rileyF m X y := rfl

/-- The scalar of the actual real matrix word is exactly the previously defined F. -/
theorem riley_real_matrix_relation_iff (m : ℕ) (hm : 2 ≤ m) (M N y : ℝ) (hMN : M*N=1) :
    rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y ↔
      rileyF (m:ℤ) ((M+N)^2) y = 0 :=
  riley_matrix_relation_iff m (by omega) M N y hMN




@[simp] theorem matrixChebS_complex_ofReal (n : ℤ) (t : ℝ) :
    matrixChebS n (t:ℂ) = (chebyshevS n t:ℂ) := by
  simpa only [matrixChebS, chebyshevS, Complex.coe_algebraMap] using
    (Polynomial.Chebyshev.algebraMap_eval_S (R := ℝ) (R' := ℂ) t n).symm

@[simp] theorem matrixRileyTau_complex_ofReal (m : ℤ) (X y : ℝ) :
    matrixRileyTau m (X:ℂ) (y:ℂ) = (rileyTau m X y:ℂ) := by
  simp [matrixRileyTau, rileyTau]

@[simp] theorem matrixRileyMu_complex_ofReal (m : ℤ) (X y : ℝ) :
    matrixRileyMu m (X:ℂ) (y:ℂ) = (rileyMu m X y:ℂ) := by
  simp [matrixRileyMu, rileyMu]

@[simp] theorem matrixRileyF_complex_ofReal (m : ℤ) (X y : ℝ) :
    matrixRileyF m (X:ℂ) (y:ℂ) = (rileyF m X y:ℂ) := by
  simp [matrixRileyF, rileyF]

/-- Actual complex matrices with real trace parameters satisfy their full word
relation exactly when the established real scalar Riley expression vanishes. -/
theorem riley_complex_matrix_relation_iff (m : ℕ) (hm : 2 ≤ m)
    (M N : ℂ) (X y : ℝ) (hMN : M*N=1) (hX : (M+N)^2=(X:ℂ)) :
    rileyMatrixA M N * (rileyMatrixWord m M N (y:ℂ))^m =
      (rileyMatrixWord m M N (y:ℂ))^m * rileyMatrixB M N (y:ℂ) ↔
      rileyF (m:ℤ) X y = 0 := by
  rw [riley_matrix_relation_iff m (by omega) M N (y:ℂ) hMN, hX,
    matrixRileyF_complex_ofReal]
  exact Complex.ofReal_eq_zero

end
end KnotHolonomy


