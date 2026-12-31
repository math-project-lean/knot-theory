import KnotHolonomy.MatrixRiley
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The eigenvalue of the explicit inverse longitude word.
This is an algebraic statement about the named matrix words. -/
namespace KnotHolonomy
noncomputable section
open Matrix

/-- Diagonal reversal is an anti-involution on two by two matrices. -/
def matrixFlip {R : Type*} (P : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![P 1 1, P 0 1; P 1 0, P 0 0]

theorem matrixFlip_mul {R : Type*} [CommRing R] (P Q : Matrix (Fin 2) (Fin 2) R) :
    matrixFlip (P*Q) = matrixFlip Q * matrixFlip P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixFlip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

@[simp] theorem matrixFlip_one {R : Type*} [CommRing R] :
    matrixFlip (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixFlip]

theorem matrixFlip_pow {R : Type*} [CommRing R] (P : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    matrixFlip (P^n) = (matrixFlip P)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, matrixFlip_mul, ih, ← pow_succ']

theorem matrixFlip_det {R : Type*} [CommRing R] (P : Matrix (Fin 2) (Fin 2) R) :
    (matrixFlip P).det = P.det := by
  simp [matrixFlip, Matrix.det_fin_two]
  ring

noncomputable def rileyMatrixReverseWord (m : ℕ) (M N y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (rileyMatrixB M N y * rileyMatrixAInv M N)^m *
    (rileyMatrixBInv M N y * rileyMatrixA M N)^m

/-- The inverse of the actual canonical product, not a matrix defined from its eigenvalue. -/
noncomputable def rileyMatrixLongitude (m : ℕ) (M N y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rileyMatrixWord m M N y)^m * (rileyMatrixReverseWord m M N y)^m)⁻¹

theorem riley_reverse_word_flip (m : ℕ) (M N y : ℂ) :
    rileyMatrixReverseWord m M N y = matrixFlip (rileyMatrixWord m N M y) := by
  simp only [rileyMatrixReverseWord, rileyMatrixWord, matrixFlip_mul, matrixFlip_pow]
  congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matrixFlip, rileyMatrixA, rileyMatrixAInv, rileyMatrixB, rileyMatrixBInv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem riley_relator_entries (M N y : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hrel : rileyMatrixA M N * P = P * rileyMatrixB M N y) :
    P 1 0 = (2-y)*P 0 1 ∧ P 1 1 = -(M-N)*P 0 1 := by
  have h00 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q 0 0) hrel
  have h01 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q 0 1) hrel
  simp [rileyMatrixA, rileyMatrixB, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct] at h00 h01
  constructor
  · linear_combination h00
  · linear_combination h01

theorem riley_relator_offdiag_ne_zero (M N y : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : P.det=1) (hrel : rileyMatrixA M N * P = P * rileyMatrixB M N y) :
    P 0 1 ≠ 0 := by
  obtain ⟨h10,h11⟩ := riley_relator_entries M N y P hrel
  intro hz
  rw [Matrix.det_fin_two, h10, h11, hz] at hd
  norm_num at hd

/-- The relator is preserved by interchanging the two inverse eigenvalues. -/
theorem riley_swapped_relation (m : ℕ) (hm : 1 ≤ m) (M N y : ℂ) (hMN : M*N=1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    rileyMatrixA N M * (rileyMatrixWord m N M y)^m =
      (rileyMatrixWord m N M y)^m * rileyMatrixB N M y := by
  have hF := (riley_matrix_relation_iff m hm M N y hMN).mp hrel
  apply (riley_matrix_relation_iff m hm N M y (by simpa [mul_comm] using hMN)).mpr
  simpa only [add_comm N M] using hF

/-- Two determinant-one relator solutions give the inverse longitude entries. -/
theorem riley_inverse_product_entries (M N y : ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.det=1) (hV : V.det=1)
    (hrelU : rileyMatrixA M N * U=U*rileyMatrixB M N y)
    (hrelV : rileyMatrixA N M * V=V*rileyMatrixB N M y) :
    (U*matrixFlip V)⁻¹ 0 0 = -(U 0 1)/(V 0 1) ∧ (U*matrixFlip V)⁻¹ 1 0 = 0 := by
  obtain ⟨hU10,hU11⟩ := riley_relator_entries M N y U hrelU
  obtain ⟨hV10,hV11⟩ := riley_relator_entries N M y V hrelV
  have hv := riley_relator_offdiag_ne_zero N M y V hV hrelV
  have hdet : (U*matrixFlip V).det=1 := by rw [Matrix.det_mul, matrixFlip_det, hU,hV]; ring
  rw [Matrix.inv_def, hdet]
  simp only [Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matrixFlip, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · apply (eq_div_iff hv).2
    rw [Matrix.det_fin_two, hV10,hV11] at hV
    rw [hU10,hU11]
    linear_combination -(U 0 1)*hV
  · rw [hU10,hU11,hV10,hV11]
    ring

/-- Off-diagonal powers have their expected Chebyshev multiplier. -/
theorem matrix_pow_offdiag (P : Matrix (Fin 2) (Fin 2) ℂ) (hd : P.det=1)
    (m : ℕ) (hm : 1 ≤ m) :
    (P^m) 0 1 = matrixChebS ((m:ℤ)-1) P.trace * P 0 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [matrix_pow_succ_chebyshev P hd]
  simp [Matrix.smul_apply, smul_eq_mul]

noncomputable def rileyLongitudeA (m : ℤ) (y : ℂ) : ℂ :=
  matrixChebS m y-matrixChebS (m-1) y
noncomputable def rileyLongitudeB (m : ℤ) (y : ℂ) : ℂ :=
  matrixChebS (m-1) y-matrixChebS (m-2) y

theorem riley_longitude_B_eq (m : ℤ) (y : ℂ) :
    rileyLongitudeB m y = matrixChebS m y+(1-y)*matrixChebS (m-1) y := by
  have h := matrixChebS_add_one (m-1) y
  rw [show m-1+1=m by omega, show m-1-1=m-2 by omega] at h
  dsimp [rileyLongitudeB]
  linear_combination -h

theorem riley_word_offdiag (m : ℕ) (hm : 1 ≤ m) (M N y : ℂ) (hMN : M*N=1) :
    (rileyMatrixWord m M N y) 0 1 = matrixChebS ((m:ℤ)-1) y *
      (M*rileyLongitudeB (m:ℤ) y-N*rileyLongitudeA (m:ℤ) y) := by
  rw [riley_matrix_word_entries m hm M N y hMN, riley_longitude_B_eq]
  rfl

theorem riley_powered_word_offdiag (m : ℕ) (hm : 1 ≤ m) (M N y : ℂ) (hMN : M*N=1) :
    ((rileyMatrixWord m M N y)^m) 0 1 =
      (matrixChebS ((m:ℤ)-1) (matrixRileyTau (m:ℤ) ((M+N)^2) y) *
        matrixChebS ((m:ℤ)-1) y) *
      (M*rileyLongitudeB (m:ℤ) y-N*rileyLongitudeA (m:ℤ) y) := by
  rw [matrix_pow_offdiag _ (riley_matrix_word_det m M N y hMN) m hm,
    riley_matrix_word_trace m hm M N y hMN, riley_word_offdiag m hm M N y hMN]
  ring

/-- The actual inverse longitude word is triangular and has the printed eigenvalue.
Its denominator is proved nonzero from the full relator and determinant one. -/
theorem riley_matrix_longitude_formula (m : ℕ) (hm : 2 ≤ m) (M N y : ℂ) (hMN : M*N=1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    M*rileyLongitudeA (m:ℤ) y-N*rileyLongitudeB (m:ℤ) y ≠ 0 ∧
    (rileyMatrixLongitude m M N y) 0 0 =
      -(N*rileyLongitudeA (m:ℤ) y-M*rileyLongitudeB (m:ℤ) y) /
        (M*rileyLongitudeA (m:ℤ) y-N*rileyLongitudeB (m:ℤ) y) ∧
    (rileyMatrixLongitude m M N y) 1 0 = 0 := by
  have hm1 : 1 ≤ m := by omega
  have hNM : N*M=1 := by simpa [mul_comm] using hMN
  let U := (rileyMatrixWord m M N y)^m
  let V := (rileyMatrixWord m N M y)^m
  have hU : U.det=1 := by simp [U, Matrix.det_pow, riley_matrix_word_det m M N y hMN]
  have hV : V.det=1 := by simp [V, Matrix.det_pow, riley_matrix_word_det m N M y hNM]
  have hrelV := riley_swapped_relation m hm1 M N y hMN hrel
  have hv : V 0 1 ≠ 0 := riley_relator_offdiag_ne_zero N M y V hV hrelV
  have huval := riley_powered_word_offdiag m hm1 M N y hMN
  have hvval := riley_powered_word_offdiag m hm1 N M y hNM
  rw [add_comm N M] at hvval
  have hden : M*rileyLongitudeA (m:ℤ) y-N*rileyLongitudeB (m:ℤ) y ≠ 0 := by
    intro hz
    have hz' : N*rileyLongitudeB (m:ℤ) y-M*rileyLongitudeA (m:ℤ) y=0 := by
      linear_combination -hz
    apply hv
    dsimp [V]
    rw [hvval,hz',mul_zero]
  have hentry := riley_inverse_product_entries M N y U V hU hV hrel hrelV
  have hlong : rileyMatrixLongitude m M N y=(U*matrixFlip V)⁻¹ := by
    rw [rileyMatrixLongitude,riley_reverse_word_flip, ← matrixFlip_pow]
  refine ⟨hden, ?_, ?_⟩
  · rw [hlong,hentry.1]
    apply (div_eq_div_iff hv hden).2
    dsimp [U,V]
    rw [huval,hvval]
    ring
  · rw [hlong]
    exact hentry.2

end
end KnotHolonomy
