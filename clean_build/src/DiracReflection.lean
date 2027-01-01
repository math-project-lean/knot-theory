import P046SymbolMatrix
import PhysicalBlocks

noncomputable section

open scoped Matrix

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

def reflection : Spin := Matrix.diagonal ![-1, 1, 1, 1]

theorem reflect_symm : reflectionᵀ = reflection := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [reflection, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem reflect_sq : reflection * reflection = 1 := by
  unfold reflection
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    fin_cases i <;> norm_num [Matrix.one_apply]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]

theorem asd_basis (i : Fin 4) :
    P046.SymbolMatrix.asd (Pi.single i (1 : ℝ)) = reflection * diracSigma i := by
  ext r c
  rw [reflection, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    norm_num [P046.SymbolMatrix.asd, Pi.single_apply, diracSigma, J₁, J₂, J₃,
      Matrix.one_apply]

def asdFin (i : Fin 4) : Spin := P046.SymbolMatrix.asd (Pi.single i (1 : ℝ))

theorem asd_source_product (i j : Fin 4) :
    (asdFin i)ᵀ * asdFin j = (diracSigma i)ᵀ * diracSigma j := by
  simp only [asdFin, asd_basis, Matrix.transpose_mul, reflect_symm]
  rw [← mul_assoc ((diracSigma i)ᵀ * reflection) reflection (diracSigma j),
    mul_assoc (diracSigma i)ᵀ reflection reflection, reflect_sq, mul_one]

theorem asd_target_product (i j : Fin 4) :
    asdFin i * (asdFin j)ᵀ =
      reflection * (diracSigma i * (diracSigma j)ᵀ) * reflection := by
  simp only [asdFin, asd_basis, Matrix.transpose_mul, reflect_symm, mul_assoc]

theorem asd_source_clifford (i j : Fin 4) :
    (asdFin i)ᵀ * asdFin j + (asdFin j)ᵀ * asdFin i =
      if i = j then (2 : ℕ) • (1 : Spin) else 0 := by
  simpa only [asd_source_product] using source_clifford i j

theorem asd_target_clifford (i j : Fin 4) :
    asdFin i * (asdFin j)ᵀ + asdFin j * (asdFin i)ᵀ =
      if i = j then (2 : ℕ) • (1 : Spin) else 0 := by
  rw [asd_target_product i j, asd_target_product j i, ← add_mul, ← mul_add, target_clifford]
  by_cases h : i = j
  · simp only [if_pos h, two_nsmul, mul_add, add_mul, mul_one, reflect_sq]
  · simp [h]

#print axioms Knot036.Chart.reflection
#print axioms Knot036.Chart.reflect_symm
#print axioms Knot036.Chart.reflect_sq
#print axioms Knot036.Chart.asd_basis
#print axioms Knot036.Chart.asdFin
#print axioms Knot036.Chart.asd_source_product
#print axioms Knot036.Chart.asd_target_product
#print axioms Knot036.Chart.asd_source_clifford
#print axioms Knot036.Chart.asd_target_clifford

end Knot036.Chart
