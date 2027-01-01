import DiracCurvature

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

def H (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (if i = b ∧ j = a then 1 else 0) - (if i = a ∧ j = b then 1 else 0)

def P (p : Fin 6) : Matrix (Fin 4) (Fin 4) ℝ :=
  H (diracPairFirst p) (diracPairSecond p)

def T : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ := ![P 3, P 4, P 5, P 3, P 4, P 5]

def U : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ := ![J₁, J₂, J₃, -J₁, -J₂, -J₃]

def V : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ := ![J₁, J₂, J₃, J₁, J₂, J₃]

def rot (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, c, c] + s • P 3

def baseSource (R : Fin 6 → Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(∑ p, U p * (∑ q, R p q • P q))

def baseTarget (R : Fin 6 → Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ p, V p * (∑ q, R p q • T q)

private theorem trace_rot_mul (c s : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (rot c s * M) =
      M 0 0 + M 1 1 + c * (M 2 2 + M 3 3) + s * (M 2 3 - M 3 2) := by
  norm_num [rot, P, H, diracPairFirst, diracPairSecond, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Fin.sum_univ_succ] <;> ring

private theorem mul_H_entry (M : Matrix (Fin 4) (Fin 4) ℝ) (a b i j : Fin 4) :
    (M * H a b) i j = (if j = a then M i b else 0) - (if j = b then M i a else 0) := by
  rw [Matrix.mul_apply]
  simp only [H, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [mul_ite, Fin.sum_univ_succ]

def rotPairTable (c s : ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![2 - 2 * c, 0, 0, -4 * c, 0, 0],
    ![0, 0, 0, 0, -2 * c - 2, -2 * s],
    ![0, 0, 0, 0, 2 * s, -2 * c - 2],
    ![-2 * c - 2, 0, 0, 0, 0, 0],
    ![0, -2 * c - 2, -2 * s, 0, 0, 0],
    ![0, 2 * s, -2 * c - 2, 0, 0, 0]]

theorem trace_rot_pair (c s : ℝ) (p q : Fin 6) :
    Matrix.trace (rot c s * (V p * T q + U p * P q)) = rotPairTable c s p q := by
  have hT : T q = P (![3,4,5,3,4,5] q) := by fin_cases q <;> rfl
  rw [hT, trace_rot_mul]
  simp only [Matrix.add_apply,P,mul_H_entry]
  fin_cases p <;> fin_cases q <;>
    norm_num [rotPairTable,U,V,diracPairFirst,diracPairSecond,J₁,J₂,J₃] <;> ring

theorem trace_rot_base_difference (R : Fin 6 → Fin 6 → ℝ) (c s : ℝ)
    (hsym : ∀ p q, R p q = R q p) (hB : R 0 3 + R 1 4 + R 2 5 = 0) :
    Matrix.trace (rot c s * (baseTarget R - baseSource R)) =
      2 * (1 - c) * (R 0 0 + R 0 3) := by
  have hLinear : Matrix.trace (rot c s * (baseTarget R - baseSource R)) =
      ∑ p, ∑ q, R p q * rotPairTable c s p q := by
    simp only [baseSource, baseTarget, sub_neg_eq_add, mul_add, Finset.mul_sum,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [← mul_add, ← Matrix.trace_add, ← mul_add, trace_rot_pair]
  have hExpand : (∑ p, ∑ q, R p q * rotPairTable c s p q) =
      (R 0 0 * (2 - 2 * c) + R 0 3 * (-4 * c)) +
      (R 1 4 * (-2 * c - 2) + R 1 5 * (-2 * s)) +
      (R 2 4 * (2 * s) + R 2 5 * (-2 * c - 2)) +
      R 3 0 * (-2 * c - 2) +
      (R 4 1 * (-2 * c - 2) + R 4 2 * (-2 * s)) +
      (R 5 1 * (2 * s) + R 5 2 * (-2 * c - 2)) := by
    simp [rotPairTable, Fin.sum_univ_succ] <;> ring
  have hB' : R 2 5 = -(R 0 3 + R 1 4) := by linarith only [hB]
  rw [hLinear, hExpand, hsym 3 0, hsym 4 1, hsym 4 2, hsym 5 1, hsym 5 2, hB']
  ring

theorem trace_rot_normal_difference (R : Fin 6 → Fin 6 → ℝ) (c s : ℝ) :
    Matrix.trace (rot c s * ((∑ q, R 3 q • P q) - (∑ q, R 3 q • T q))) = 2 * s * R 3 0 := by
  have hPair (q : Fin 6) :
      Matrix.trace (rot c s * (P q - T q)) = if q = 0 then 2 * s else 0 := by
    rw [trace_rot_mul]
    fin_cases q <;>
      norm_num [P, T, H, diracPairFirst, diracPairSecond, Matrix.sub_apply] <;> ring
  have hLinear : Matrix.trace (rot c s * ((∑ q, R 3 q • P q) - (∑ q, R 3 q • T q))) =
      ∑ q, R 3 q * Matrix.trace (rot c s * (P q - T q)) := by
    simp only [mul_sub, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Finset.sum_sub_distrib]
  rw [hLinear]
  simp [hPair, Fin.sum_univ_succ] <;> ring

theorem trace_rot_symbol_sum (c s : ℝ) (p : Fin 6) :
    Matrix.trace (rot c s * (U p + V p)) = if p = 0 then -4 * s else 0 := by
  rw [trace_rot_mul]
  fin_cases p <;> norm_num [U, V, J₁, J₂, J₃, Matrix.add_apply] <;> ring

#print axioms H
#print axioms P
#print axioms T
#print axioms U
#print axioms V
#print axioms rot
#print axioms baseSource
#print axioms baseTarget
#print axioms trace_rot_pair
#print axioms trace_rot_base_difference
#print axioms trace_rot_normal_difference
#print axioms trace_rot_symbol_sum

end Knot036.Gaussian
end
