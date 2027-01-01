import JetCorrection
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

def J₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]

def J₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -1, 0, 0, 0;
     0, -1, 0, 0]

def J₃ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     0, 0, -1, 0;
     0, 1, 0, 0;
     -1, 0, 0, 0]

def selfDualJ : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := ![J₁, J₂, J₃]

theorem selfDualJ_transpose (i : Fin 3) : (selfDualJ i)ᵀ = -(selfDualJ i) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [selfDualJ, J₁, J₂, J₃, Matrix.transpose_apply, Matrix.neg_apply]

theorem selfDualJ_square (i : Fin 3) : selfDualJ i * selfDualJ i = -1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [selfDualJ, J₁, J₂, J₃, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem selfDualJ_orthogonal (i : Fin 3) : (selfDualJ i)ᵀ * selfDualJ i = 1 := by
  rw [selfDualJ_transpose, neg_mul, selfDualJ_square, neg_neg]

theorem J₁_mul_J₂ : J₁ * J₂ = J₃ := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [J₁, J₂, J₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem J₂_mul_J₃ : J₂ * J₃ = J₁ := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [J₁, J₂, J₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem J₃_mul_J₁ : J₃ * J₁ = J₂ := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [J₁, J₂, J₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem trace_selfDualJ_mul (i j : Fin 3) :
    Matrix.trace (selfDualJ i * selfDualJ j) = if i = j then -4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [selfDualJ, J₁, J₂, J₃, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_succ]

variable {I : Type*} [Fintype I]

def curvatureAction (A : Fin 3 → Matrix I I ℝ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  ∑ i, selfDualJ i ⊗ₖ A i

def sourceCurvature (A B : Fin 3 → Matrix I I ℝ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  -(curvatureAction (fun i => A i - B i))

def targetCurvature (A B : Fin 3 → Matrix I I ℝ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  curvatureAction (fun i => A i + B i)

theorem trace_curvatureAction_mul (A B : Fin 3 → Matrix I I ℝ) :
    Matrix.trace (curvatureAction A * curvatureAction B) = -4 * ∑ i, Matrix.trace (A i * B i) := by
  simp only [curvatureAction, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_selfDualJ_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j : Fin 3, (if i = j then -4 else 0) * Matrix.trace (A i * B j)) =
        (if i = i then -4 else 0) * Matrix.trace (A i * B i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    _ = _ := by simp

private theorem trace_polarization (A B : Matrix I I ℝ) :
    Matrix.trace ((A - B) * (A - B)) - Matrix.trace ((A + B) * (A + B)) =
      -4 * Matrix.trace (A * B) := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm B A]
  ring

variable [DecidableEq I]

theorem curvature_trace_difference (A B : Fin 3 → Matrix I I ℝ) :
    Matrix.trace (sourceCurvature A B ^ 2) - Matrix.trace (targetCurvature A B ^ 2) =
      16 * ∑ i, Matrix.trace (A i * B i) := by
  simp only [pow_two, sourceCurvature, targetCurvature, neg_mul_neg, trace_curvatureAction_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  calc
    _ = -4 * (∑ i, -4 * Matrix.trace (A i * B i)) :=
      congrArg (fun t : ℝ => -4 * t) (Finset.sum_congr rfl (fun i _ => trace_polarization (A i) (B i)))
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem curvature_trace_density (A B : Fin 3 → Matrix I I ℝ) :
    ((4 * Real.pi) ^ 2)⁻¹ * (1 / 2 : ℝ) *
      (Matrix.trace (sourceCurvature A B ^ 2) - Matrix.trace (targetCurvature A B ^ 2)) =
      (1 / (2 * Real.pi ^ 2)) * ∑ i, Matrix.trace (A i * B i) := by
  rw [curvature_trace_difference]
  field_simp [Real.pi_ne_zero] <;> ring

#print axioms J₁
#print axioms J₂
#print axioms J₃
#print axioms selfDualJ
#print axioms selfDualJ_transpose
#print axioms selfDualJ_square
#print axioms selfDualJ_orthogonal
#print axioms J₁_mul_J₂
#print axioms J₂_mul_J₃
#print axioms J₃_mul_J₁
#print axioms trace_selfDualJ_mul
#print axioms curvatureAction
#print axioms sourceCurvature
#print axioms targetCurvature
#print axioms trace_curvatureAction_mul
#print axioms curvature_trace_difference
#print axioms curvature_trace_density

end Knot036.Gaussian
end
