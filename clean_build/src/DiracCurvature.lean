import CurvatureTrace

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

def diracSigma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := ![1, J₁, J₂, J₃]

theorem diracSigma_zero : diracSigma 0 = 1 := rfl

theorem diracSigma_succ (i : Fin 3) : diracSigma i.succ = selfDualJ i := rfl

private theorem J₁T : J₁ᵀ = -J₁ := selfDualJ_transpose 0
private theorem J₂T : J₂ᵀ = -J₂ := selfDualJ_transpose 1
private theorem J₃T : J₃ᵀ = -J₃ := selfDualJ_transpose 2
private theorem J₁Sq : J₁ * J₁ = -1 := selfDualJ_square 0
private theorem J₂Sq : J₂ * J₂ = -1 := selfDualJ_square 1
private theorem J₃Sq : J₃ * J₃ = -1 := selfDualJ_square 2

private theorem J₂_mul_J₁ : J₂ * J₁ = -J₃ := by
  simpa only [Matrix.transpose_mul, J₁T, J₂T, J₃T, neg_mul_neg] using
    congrArg Matrix.transpose J₁_mul_J₂

private theorem J₃_mul_J₂ : J₃ * J₂ = -J₁ := by
  simpa only [Matrix.transpose_mul, J₁T, J₂T, J₃T, neg_mul_neg] using
    congrArg Matrix.transpose J₂_mul_J₃

private theorem J₁_mul_J₃ : J₁ * J₃ = -J₂ := by
  simpa only [Matrix.transpose_mul, J₁T, J₂T, J₃T, neg_mul_neg] using
    congrArg Matrix.transpose J₃_mul_J₁

attribute [local simp] J₁T J₂T J₃T J₁Sq J₂Sq J₃Sq
  J₂_mul_J₁ J₃_mul_J₂ J₁_mul_J₃ J₁_mul_J₂ J₂_mul_J₃ J₃_mul_J₁

theorem source_clifford (a b : Fin 4) :
    (diracSigma a)ᵀ * diracSigma b + (diracSigma b)ᵀ * diracSigma a =
      if a = b then (2 : ℕ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [diracSigma, neg_mul, one_add_one_eq_two]

theorem target_clifford (a b : Fin 4) :
    diracSigma a * (diracSigma b)ᵀ + diracSigma b * (diracSigma a)ᵀ =
      if a = b then (2 : ℕ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [diracSigma, mul_neg, one_add_one_eq_two]

def diracPairFirst : Fin 6 → Fin 4 := ![0, 0, 0, 2, 3, 1]
def diracPairSecond : Fin 6 → Fin 4 := ![1, 2, 3, 3, 1, 2]

private theorem source_symbol_word (p : Fin 6) :
    (diracSigma (diracPairFirst p))ᵀ * diracSigma (diracPairSecond p) =
      ![J₁, J₂, J₃, -J₁, -J₂, -J₃] p := by
  fin_cases p <;> simp [diracPairFirst, diracPairSecond, diracSigma, neg_mul]

private theorem target_symbol_word (p : Fin 6) :
    diracSigma (diracPairFirst p) * (diracSigma (diracPairSecond p))ᵀ =
      ![-J₁, -J₂, -J₃, -J₁, -J₂, -J₃] p := by
  fin_cases p <;> simp [diracPairFirst, diracPairSecond, diracSigma, mul_neg]

variable {I : Type*}

def diracPairCurvature (A B : Fin 3 → Matrix I I ℝ) : Fin 6 → Matrix I I ℝ :=
  ![A 0, A 1, A 2, B 0, B 1, B 2]

def sourceSymbolCurvature (A B : Fin 3 → Matrix I I ℝ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  -(∑ p, ((diracSigma (diracPairFirst p))ᵀ * diracSigma (diracPairSecond p)) ⊗ₖ
    diracPairCurvature A B p)

def targetSymbolCurvature (A B : Fin 3 → Matrix I I ℝ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  -(∑ p, (diracSigma (diracPairFirst p) * (diracSigma (diracPairSecond p))ᵀ) ⊗ₖ
    diracPairCurvature A B p)

theorem source_symbol_curvature_eq (A B : Fin 3 → Matrix I I ℝ) :
    sourceSymbolCurvature A B = sourceCurvature A B := by
  ext s t
  simp [sourceSymbolCurvature, sourceCurvature, curvatureAction, source_symbol_word,
    diracPairCurvature, selfDualJ, Fin.sum_univ_succ, Matrix.sum_apply, Matrix.kroneckerMap_apply] <;> ring

theorem target_symbol_curvature_eq (A B : Fin 3 → Matrix I I ℝ) :
    targetSymbolCurvature A B = targetCurvature A B := by
  ext s t
  simp [targetSymbolCurvature, targetCurvature, curvatureAction, target_symbol_word,
    diracPairCurvature, selfDualJ, Fin.sum_univ_succ, Matrix.sum_apply, Matrix.kroneckerMap_apply] <;> ring

theorem trace_selfDualJ (i : Fin 3) : Matrix.trace (selfDualJ i) = 0 := by
  have h : Matrix.trace (selfDualJ i) = -Matrix.trace (selfDualJ i) := by
    calc
      _ = Matrix.trace (selfDualJ i)ᵀ := (Matrix.trace_transpose _).symm
      _ = _ := by rw [selfDualJ_transpose, Matrix.trace_neg]
  linarith

private theorem curvatureAction_color_trace [Fintype I] (F : Fin 3 → Matrix I I ℝ)
    (s t : Fin 4) :
    (∑ i, curvatureAction F (s, i) (t, i)) =
      ∑ k, selfDualJ k s t * Matrix.trace (F k) := by
  simp only [curvatureAction, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]

private theorem curvatureAction_symbol_trace (F : Fin 3 → Matrix I I ℝ) (i j : I) :
    (∑ s, curvatureAction F (s, i) (s, j)) = 0 := by
  simp only [curvatureAction, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, Matrix.trace (selfDualJ k) * F k i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    _ = 0 := by simp [trace_selfDualJ]

theorem source_curvature_color_trace [Fintype I] (A B : Fin 3 → Matrix I I ℝ)
    (hA : ∀ k, Matrix.trace (A k) = 0) (hB : ∀ k, Matrix.trace (B k) = 0)
    (s t : Fin 4) : (∑ i, sourceCurvature A B (s, i) (t, i)) = 0 := by
  simp only [sourceCurvature, Matrix.neg_apply, Finset.sum_neg_distrib, curvatureAction_color_trace]
  simp [Matrix.trace_sub, hA, hB]

theorem target_curvature_color_trace [Fintype I] (A B : Fin 3 → Matrix I I ℝ)
    (hA : ∀ k, Matrix.trace (A k) = 0) (hB : ∀ k, Matrix.trace (B k) = 0)
    (s t : Fin 4) : (∑ i, targetCurvature A B (s, i) (t, i)) = 0 := by
  simp [targetCurvature, curvatureAction_color_trace, Matrix.trace_add, hA, hB]

theorem source_curvature_symbol_trace (A B : Fin 3 → Matrix I I ℝ)
    (i j : I) : (∑ s, sourceCurvature A B (s, i) (s, j)) = 0 := by
  simp [sourceCurvature, Matrix.neg_apply, Finset.sum_neg_distrib, curvatureAction_symbol_trace]

theorem target_curvature_symbol_trace (A B : Fin 3 → Matrix I I ℝ)
    (i j : I) : (∑ s, targetCurvature A B (s, i) (s, j)) = 0 := by
  exact curvatureAction_symbol_trace (fun k => A k + B k) i j

#print axioms diracSigma
#print axioms diracSigma_zero
#print axioms diracSigma_succ
#print axioms source_clifford
#print axioms target_clifford
#print axioms diracPairFirst
#print axioms diracPairSecond
#print axioms diracPairCurvature
#print axioms sourceSymbolCurvature
#print axioms targetSymbolCurvature
#print axioms source_symbol_curvature_eq
#print axioms target_symbol_curvature_eq
#print axioms trace_selfDualJ
#print axioms source_curvature_color_trace
#print axioms target_curvature_color_trace
#print axioms source_curvature_symbol_trace
#print axioms target_curvature_symbol_trace

end Knot036.Gaussian
end
