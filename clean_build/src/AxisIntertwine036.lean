import AxisRotation036
import FixedTrace036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

open Set
open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

open Gaussian

private theorem tangent_symbol_commutes (i : Fin 2) (c s : ℝ) :
    asdFin (Fin.castAdd 2 i) * rot c s = rot c s * asdFin (Fin.castAdd 2 i) := by
  have hZero : asdFin 0 = reflection := by
    rw [asdFin, asd_basis, diracSigma_zero, mul_one]
  have hOne : asdFin 1 = (!![0, -1, 0, 0;
      -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] : Spin) := by
    rw [asdFin, asd_basis]
    change reflection * J₁ = _
    apply Matrix.ext
    intro j k
    rw [reflection, Matrix.diagonal_mul]
    fin_cases j <;> fin_cases k <;> norm_num [J₁]
  fin_cases i
  · change asdFin 0 * rot c s = rot c s * asdFin 0
    rw [hZero]
    apply Matrix.ext
    intro j k
    rw [reflection, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases j <;> fin_cases k <;>
      norm_num [rot, Gaussian.P, Gaussian.H, diracPairFirst, diracPairSecond,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
  · change asdFin 1 * rot c s = rot c s * asdFin 1
    rw [hOne]
    apply Matrix.ext
    intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, rot, Gaussian.P, Gaussian.H,
        diracPairFirst, diracPairSecond, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul] <;> ring

theorem same_axis_action (R : Plane → Frame4) (H Z : ZeroMatrix) (δ : TangentMat)
    (c s : ℝ) (hr : planeMatrix δ = rot c s) (y : Plane) (hf : δ y = y)
    (h₂ : R y (unit 2) 0 = 0) (h₃ : R y (unit 3) 0 = 0) (L : Hue)
    (hH : fibreMatrix (H y) = rot c (-s) ⊗ₖ L)
    (he : ∀ t : Fin 4, (∑ j, δ (unit j) t • frameSymbol primary (frameMap R) j y) * H y =
      Z y * frameSymbol primary (frameMap R) t (δ y)) :
    Z y = H y := by
  let a := frameSymbol primary (frameMap R)
  let b := frameSymbol secondary (frameMap R)
  have h₀ (v : Plane) : δ v 0 = v 0 := (rot_action δ c s hr v).1
  have hSum : (∑ j, δ (unit j) 0 • a j y) = a 0 y := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [h₀]
      simp [unit]
    · intro i _ hi
      rw [h₀]
      simp [unit, Ne.symm hi] <;> exact zero_smul ℝ (a i y)
    · simp
  have hInter : a 0 y * H y = Z y * a 0 y := by
    have ht := he 0
    rw [hf] at ht
    exact (congrArg (· * H y) hSum.symm).trans ht
  have hBasis (i : Fin 2) : primary (Fin.castAdd 2 i) * H y = H y * primary (Fin.castAdd 2 i) := by
    apply fibreMatrix_injective
    simp only [fibreMatrix_mul, primary_matrix, hH, ← Matrix.mul_kronecker_mul, one_mul,
      mul_one, tangent_symbol_commutes i c (-s)]
  have hP0 : primary 0 * H y = H y * primary 0 := hBasis 0
  have hP1 : primary 1 * H y = H y * primary 1 := hBasis 1
  have hTangential : a 0 y = R y (unit 0) 0 • primary 0 + R y (unit 1) 0 • primary 1 := by
    change (∑ j : Fin 4, R y (unit j) 0 • primary j) = _
    simp only [Fin.sum_univ_four,h₂,h₃]
    have v (i : Fin 4) : (0:ℝ) • primary i = 0 := zero_smul ℝ (primary i)
    rw [v 2,v 3,add_zero,add_zero]
  have hComm : a 0 y * H y = H y * a 0 y := by
    simp only [hTangential, add_mul, mul_add, op_smul_mul, op_mul_smul, hP0, hP1]
  have hCancel : Z y * a 0 y = H y * a 0 y := hInter.symm.trans hComm
  let r : ℝ := -(2 : ℝ) * frameMetric (frameMap R) 0 0 y
  have hNonzero : r ≠ 0 := mul_ne_zero (by norm_num) (frame_metric_pos R y 0).ne'
  have hClifford : a 0 y * b 0 y + a 0 y * b 0 y = r • (1 : FlatOp) :=
    frame_clifford primary secondary primary_clifford (frameMap R) univ y (mem_univ _) 0 0
  have hBoth : Z y * (a 0 y * b 0 y + a 0 y * b 0 y) =
      H y * (a 0 y * b 0 y + a 0 y * b 0 y) := by
    simp only [mul_add, ← mul_assoc, hCancel]
  rw [hClifford, op_mul_smul, op_mul_smul, mul_one, mul_one] at hBoth
  simpa only [smul_smul, inv_mul_cancel₀ hNonzero, one_smul] using
    congrArg (fun A : FlatOp => r⁻¹ • A) hBoth

#print axioms same_axis_action

end Knot036.Chart
